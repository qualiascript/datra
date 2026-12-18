{-# LANGUAGE GADTs #-}

-- | Internal runtime representation shared by DatraTypes evaluation modules.
-- Constructors stay internal; the public 'DatraTypes' module exposes only the
-- observations and checked operations needed by the AST interpreter.
module Evaluation.Value
  ( SyntaxCategory (..)
  , IntegerRangeKind (..)
  , PrimitiveType (..)
  , DatraType
  , DatraTypeFamily (..)
  , structuralDatraType
  , composedStructuralDatraType
  , functionDatraType
  , primitiveDatraType
  , expressionBlockDatraType
  , datraTypeFamily
  , NamePrivacy (..)
  , BinderName
  , makeBinderName
  , binderNameLanguage
  , binderNamePrivacy
  , ParameterSlotTag
  , ParameterSlotIndex
  , MatchedNamedBinding (..)
  , MatchedArgumentBindings (..)
  , PreparedFunctionArgument (..)
  , EvaluatedFunctionInvocation (..)
  , FunctionSource
  , makeFunctionSource
  , applyFunctionSource
  , specifyFunctionSource
  , EvaluatedFunction (..)
  , CompiledTemplateResult
  , NonEmptyStringLang
  , functionSyntaxEquivalent
  , makeFunctionValue
  , makeRefinedFunctionValue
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
  , ExplicitOrigin (..)
  , EvaluatedExplicit (..)
  , RangeAccessPolicy (..)
  , EvaluatedRange (..)
  , EvaluatedNaturalRange (..)
  , EvaluatedValuedNaturalRange (..)
  , EvaluatedIntegerRange (..)
  , EvaluatedValuedIntegerRange (..)
  , EvaluatedEither (..)
  , DependentArgumentIdentity (..)
  , identifierIdentitiesCompatible
  , IdentifierNameRule (..)
  , EvaluatedDependentArgumentType (..)
  , evaluatedIdentifierIdentity
  , valuesProveEqual
  , decideValueEquality
  , canonicalResultsProveEqual
  , decideCanonicalEquality
  , DependentSumStructure (..)
  , EvaluatedDependentSum (..)
  , InterpretedTotalAtlasMap (..)
  , EvaluatedAtlasMapFederationMember (..)
  , EvaluatedSpecification (..)
  , ValueForm (..)
  , ValuePresentation (..)
  , SomeSuperEllipsisInsertion
  , InsertionCapability (..)
  , OrdinalOrderedValues (..)
  , InterpretedMap (..)
  , NamedMember (..)
  , PreparedDependentSlot (..)
  , PreparedDependentDeclaration (..)
  , preparedDeclarationCaptures
  , preparedDeclarationTemplate
  , DeclarationSourceWitness (..)
  , decideSourceWitnessEquality
  , ValueImageCollision (..)
  , ValueImageProofDecision (..)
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
  , EvaluatedDependentDeclaration
  , EvaluatedDependentDeclarationBranch (..)
  , DependentDeclarationBranchApplication (..)
  , NamedNamespace (..)
  , OrdinalMemberProjection (..)
  , DeclarationFamilyEnumeration (..)
  , DependentDeclarationFamily (..)
  , makeDependentDeclarationBranchValue
  , dependentDeclarationBranchApplication
  , withDependentDeclarationFamily
  , emptyNamedNamespace
  , emptyDependentDeclarationFamily
  , valueDeclarationFamily
  , singletonNamedNamespace
  , appendNamedNamespaces
  , appendDependentDeclarationFamilies
  , unionNamedNamespaces
  , unionDependentDeclarationFamilies
  , specificationTargetPresentation
  , specifyDependentDeclarationFamily
  , emptyOrdinalMemberProjection
  , appendOrdinalMemberProjections
  , appendOrdinalMemberAvailability
  , coalizePreferredEnumeration
  , privatePrefixByte
  , InterpretedAtlasMapFederationPrimitive (..)
  , InterpretedAtlasMapFederation
  , IntegerLimit (..)
  , RangeDirection (..)
  , IntegerRangeEndpoint (..)
  , IntegerRangeDescription (..)
  , ValueSemantics (..)
  , EvaluationIdentity
  , rootEvaluationIdentity
  , hostEvaluationIdentity
  , moduleEvaluationIdentity
  , rewriteEvaluationIdentity
  , childEvaluationIdentity
  , DynamicScopeLabel (..)
  , ScopeActivation (..)
  , Scope (..)
  , ScopeHandoff (..)
  , DependentDeclarationImplementation (..)
  , DependentDeclarationBinding (..)
  , DeclarationOccurrence (..)
  , ScopedDependentDeclaration (..)
  , DeclarationLayerImportPolicy (..)
  , DependentDeclarationLayerContent (..)
  , OpenedDeclarationProvider (..)
  , DependentDeclarationLayer (..)
  , layerDeclarationGroup
  , layerContent
  , layerIsLocal
  , layerContentIsEmpty
  , dependentDeclarationLayerMembers
  , DeclarationGroup (..)
  , declarationGroupMembers
  , declarationGroupEntries
  , ScopeProtectionPolicy (..)
  , ScopeProtection (..)
  , CanonicalResult (..)
  , InterpretedValue
  , InterpretedValueTotality (..)
  , InterpretedValueLength (..)
  , lengthableOrderType
  , interpretedLengthable
  , makeInterpretedValue
  , neverValue
  , isEmptyMap
  , interpretedScopeProtection
  , protectInterpretedValue
  , withoutScopeProtection
  , makeSingletonInterpretedValue
  , makeListDependentSumValue
  , makeStreamDependentSumValue
  , attachExistentialDependentSum
  , dependentSumView
  , dependentSumElementType
  , hasDependentArgumentFamily
  , withSpecificationTargetEvidence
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
  , interpretedForm
  , mapEitherAlternatives
  , interpretedInsertionCapability
  , interpretedMap
  , interpretedAtlasMapFederation
  , interpretedTotalAtlasMap
  , interpretedSemantics
  , interpretedIntegerRangeDescription
  , withIntegerRangeDescription
  , interpretedCanonicalValueWitness
  , interpretedFunctionInverse
  , withFunctionInverse
  , interpretedDatraType
  , interpretedValueHasTotalMap
  , interpretedTypeIsTotal
  , interpretedCanonicalResult
  , interpretedSemanticResult
  , withInterpretedSemantics
  , withCanonicalValueWitness
  , interpretedValueKind
  , interpretedStringTemplate
  , interpretedDependentDeclarationFamily
  , interpretedExplicitOrdinal
  , interpretedSpecificationSourceValue
  , interpretedSpecificationValues
  , interpretedAssignmentValues
  , interpretedSpecificationTargetEvidence
  , interpretedFederationSpecificationBranches
  , interpretedFederationSpecificationSourceValue
  , interpretedInteger
  , interpretedFormulationLevel
  , interpretedRangeDescription
  , interpretedMapFinalOrderType
  , interpretedMapValueAt
  , interpretedMapValueAtChecked
  , explicitOrdinal
  , explicitInsertion
  , rangeDescription
  , evaluatedRangeLevel
  , evaluatedRangeAccessPolicy
  , rangeInsertion
  , naturalRangeAsEvaluatedRange
  , valuedNaturalRangeAsEvaluatedRange
  , valueRanges
  , emptyInterpretedMap
  , singletonMap
  , emptyOrdinalOrderedValues
  , singletonOrdinalOrderedValues
  , appendOrdinalOrderedValues
  , appendSomeSuperEllipsisInsertion
  ) where

import Control.Monad (guard)
import Data.Foldable qualified as Foldable
import Data.Maybe (catMaybes)
import BooleanType (DatraBoolean (..))
import AtlasMapFederationExpression
  ( AtlasMapFederationExpression (SingletonAtlasMapFederation) )
import Data.List.NonEmpty (NonEmpty)
import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST
  ( DeclarationModifier
  , DependentDeclaration
  , Expression
  , IdentifierExpression
  , SimpleIdentifierString (..)
  )
import DatraTypes.EvaluationIdentity
import DatraTypes.FunctionSource
  ( makeFunctionSource
  , applyFunctionSource
  , specifyFunctionSource
  )
import DatraTypes.ExpressionBlock (ExpressionBlock)
import DatraTypes.NativeDeclarationHook (NativeDeclarationHook)
import DatraLanguage.ContextualRole (ContextualRole)
import DatraLanguage.Identifier (privateIdentifierPrefixCharacter)
import DatraLanguage.SlotIndex (SlotIndex, slotOffset)
import DatraTypes.Strings.Internal.Byte (DatraByte, datraByteFromChar)
import DatraTypes.Strings.Internal.Lang
  ( NonEmptyStringLang
  , StringLang
  , langEmpty
  , langIsEmpty
  , langMember
  , langUnion
  , nonEmptyLangStartsWithByte
  )
import DatraTypes.Strings.Internal.Template
  ( CompiledStringTemplate
  , CompiledTemplateResult (..)
  , CompiledTemplateSegment (..)
  , compiledTemplateResultSegments
  )
import DatraTypes.Strings.Internal.Text
  ( NonEmptyDatraString
  , fromCharString
  )
import Evaluation.Specification.Decision (Decision (..), decideAll, mapDecision)
import DatraTypes.Scope.Protection (ScopeHandoffDecision)
import DatraOrdinal
  ( Ordinal
  , addOrdinals
  , finiteOrdinal
  , naturalAtOrdinal
  , naturalsBelow
  , ordinalLT
  , subtractOrdinal
  , omega
  )
import FoliageMap (FoliageMap, foliageMap, foliageMapPositionAt)
import Evaluation.Error
  ( InterpretedValueKind (..)
  , InterpretingError (..)
  , NameOverlap (..)
  )
import Evaluation.DatraType
import Evaluation.Value.Semantics
import MapOperators.OrderedAtlasMap
  ( OrdinalOrderedValues (..)
  , appendOrdinalOrderedValues
  , emptyOrdinalOrderedValues
  , singletonOrdinalOrderedValues
  )
import Numeric.Natural (Natural)
import NaturalRange qualified
import ValuedNaturalRange qualified
import IntegerRange qualified
import ValuedIntegerRange qualified
import NumericalOperators.NumericalOperand
  ( SomeSuperEllipsis
  , someSuperEllipsisLevel
  )
import SuperEllipsisInsertion
  ( SomeSuperEllipsisInsertion
  , appendSomeSuperEllipsisInsertion
  , eraseSuperEllipsisInsertion
  )
import SuperEllipsisRange qualified as Range
import SuperEllipsisValue
  ( SuperEllipsisValue
  , superEllipsisValueInsertion
  , superEllipsisValueOrdinal
  )

data ExplicitOrigin = NaturalOrigin | ComputedOrigin

data EvaluatedExplicit where
  EvaluatedExplicit
    :: Natural
    -> ExplicitOrigin
    -> SuperEllipsisValue target scope
    -> EvaluatedExplicit

-- | The behavior retained by a range when it is later used as an access
-- selector.  Range values share a normalized insertion representation, but
-- their surface families deliberately do not share access semantics.
data RangeAccessPolicy
  = ClippableConcreteRange
  | ClippableRangeFederation
  | ExactRangeInsertion
  deriving (Eq)

data EvaluatedRange where
  EvaluatedRange
    :: Natural
    -> RangeAccessPolicy
    -> Range.SuperEllipsisRange target scope
    -> EvaluatedRange

data EvaluatedNaturalRange where
  EvaluatedNaturalRange
    :: NaturalRange.NaturalRange rangeScope federationScope
    -> EvaluatedNaturalRange

data EvaluatedValuedNaturalRange where
  EvaluatedValuedNaturalRange
    :: ValuedNaturalRange.ValuedNaturalRange rangeScope federationScope
    -> EvaluatedValuedNaturalRange

data EvaluatedIntegerRange where
  EvaluatedIntegerRange
    :: IntegerRange.IntegerRange rangeScope federationScope
    -> EvaluatedIntegerRange

data EvaluatedValuedIntegerRange where
  EvaluatedValuedIntegerRange
    :: ValuedIntegerRange.ValuedIntegerRange rangeScope federationScope
    -> EvaluatedValuedIntegerRange

-- | A proven-disjoint federation union. The alternatives remain separate so
-- selection can record its route, but that internal route does not make equal
-- or overlapping Atlas maps distinct.
data EvaluatedEither = EvaluatedEither
  { evaluatedEitherLeft :: InterpretedValue
  , evaluatedEitherRight :: InterpretedValue
  }

data IdentifierNameRule
  = FixedIdentifierNames NonEmptyStringLang
  | SourceIdentifierNames (Maybe Expression)
      (InterpretedValue -> Either InterpretingError InterpretedValue)

data EvaluatedDependentArgumentType = EvaluatedDependentArgumentType
  { evaluatedIdentifierNameRule :: IdentifierNameRule
  , evaluatedIdentifierName :: InterpretedValue
  , evaluatedIdentifierUnderlying :: InterpretedValue
  }

evaluatedIdentifierIdentity :: EvaluatedDependentArgumentType -> DependentArgumentIdentity
evaluatedIdentifierIdentity identifier = case evaluatedIdentifierNameRule identifier of
  FixedIdentifierNames names -> FixedIdentifierNameIdentity names
  SourceIdentifierNames identity _ ->
    maybe OpaqueIdentifierNameIdentity SourceIdentifierNameIdentity identity

valuesProveEqual :: InterpretedValue -> InterpretedValue -> Bool
valuesProveEqual left right =
  canonicalResultsProveEqual (interpretedSemanticResult left) (interpretedSemanticResult right)

-- | Decide semantic equality between two evaluated values.
decideValueEquality :: InterpretedValue -> InterpretedValue -> Decision ()
decideValueEquality left right =
  decideCanonicalEquality (interpretedSemanticResult left)
    (interpretedSemanticResult right)

-- | Structural provenance that remains meaningful after a source-level
-- declaration has been evaluated.  This records constructors recognized by
-- their ordinary expression shape; it does not retain or inspect a binding
-- name from the standard library.
data DependentSumStructure
  = ExistentialDependentSum
  | ListDependentSum InterpretedValue
  | StreamDependentSum InterpretedValue

-- | A dependent sum keeps its ordinary structural approximation for map
-- operations and its exact left-to-right membership procedure for typing.
data EvaluatedDependentSum = EvaluatedDependentSum
  { evaluatedDependentSumStaticTarget :: InterpretedValue
  , evaluatedDependentSumSpecify
      :: InterpretedValue -> Either InterpretingError InterpretedValue
  , evaluatedDependentSumAccess
      :: Maybe
          (InterpretedValue -> Either InterpretingError InterpretedValue)
  , evaluatedDependentSumReservationTarget :: Maybe InterpretedValue
  , evaluatedDependentSumStructure :: DependentSumStructure
  }

-- | Runtime erasure of the proof-bearing 'TotalAtlasMap'.  This certificate
-- is attached only by constructors known to give every final-page region a
-- singleton value; being a singleton federation is not sufficient by itself.
newtype InterpretedTotalAtlasMap = InterpretedTotalAtlasMap
  { interpretedTotalAtlasMapUnderlying :: InterpretedMap
  }

-- | The selected member stays tagged by federation family. Primitive range
-- members remain distinct even when they carry the same natural; a singleton
-- federation records the canonical identity of its sole total-map member.
data EvaluatedAtlasMapFederationMember
  = EvaluatedNaturalRangeMember NaturalRange.NaturalSubrangeDescription
  | EvaluatedValuedNaturalRangeMember Natural
  | EvaluatedIntegerRangeMember IntegerRange.IntegerSubrangeDescription
  | EvaluatedValuedIntegerRangeMember Integer
  | EvaluatedStringTemplateMember [InterpretedValue]
  | EvaluatedEitherMember
      DatraBoolean
      EvaluatedAtlasMapFederationMember
  | EvaluatedArgumentativeMapMember
      InterpretedValue
      EvaluatedAtlasMapFederationMember
  | EvaluatedDependentArgumentTypeMember
      (Maybe EvaluatedAtlasMapFederationMember)
      EvaluatedAtlasMapFederationMember
  | EvaluatedDependentSumMember InterpretedValue
  | EvaluatedCanonicalTypeMember CanonicalResult
  | EvaluatedSingletonAtlasMapMember CanonicalResult
  | EvaluatedSequentialAtlasMapMember [EvaluatedAtlasMapFederationMember]
  | EvaluatedExpansionAtlasMapMember
      EvaluatedAtlasMapFederationMember
      EvaluatedAtlasMapFederationMember
  | EvaluatedConcatenatedAtlasMapMember [EvaluatedAtlasMapFederationMember]

-- | Erased semantic witness for a successful specification.
data EvaluatedSpecification = EvaluatedSpecification
  { evaluatedSpecificationSourceValue :: InterpretedValue
  , evaluatedSpecificationSource :: InterpretedTotalAtlasMap
  , evaluatedSpecificationTarget :: InterpretedValue
  , evaluatedSpecificationMember :: EvaluatedAtlasMapFederationMember
  }

-- | Structural privacy attribute precomputed once when a binder or parameter
-- name family is evaluated. Generic binding and slot-routing logic inspects
-- this attribute instead of strings or underscores.
data NamePrivacy
  = PublicName
  | PrivateName
  deriving (Eq, Show)

-- | Opaque evaluated binder namespace. Deliberately has no 'Eq' instance so
-- generic binding, slot routing, and callers cannot compare binder names with
-- raw equality and must use explicit semantic operations (overlap, subset,
-- reference membership, or slot-index identity).
data BinderName = BinderName
  { binderNameLanguage :: !NonEmptyStringLang
  , binderNamePrivacy :: !NamePrivacy
  }
  deriving (Show)

privatePrefixByte :: Maybe DatraByte
privatePrefixByte = datraByteFromChar privateIdentifierPrefixCharacter

-- | Construct an opaque 'BinderName', precomputing its structural privacy once
-- via universal underscore-prefix inclusion.
makeBinderName :: NonEmptyStringLang -> BinderName
makeBinderName lang =
  BinderName
    { binderNameLanguage = lang
    , binderNamePrivacy =
        if maybe False (`nonEmptyLangStartsWithByte` lang) privatePrefixByte
          then PrivateName
          else PublicName
    }

data ParameterSlotTag

type ParameterSlotIndex = SlotIndex ParameterSlotTag

data MatchedNamedBinding = MatchedNamedBinding
  { matchedBindingSlotIndex :: !ParameterSlotIndex
  , matchedBindingName :: !BinderName
  , matchedBindingValue :: !InterpretedValue
  }

data MatchedArgumentBindings = MatchedArgumentBindings
  { matchedGenericBindings :: [(Int, InterpretedValue)]
  , matchedNamedBindings :: [MatchedNamedBinding]
  }

instance Semigroup MatchedArgumentBindings where
  MatchedArgumentBindings g1 n1 <> MatchedArgumentBindings g2 n2 =
    MatchedArgumentBindings (g1 <> g2) (n1 <> n2)

instance Monoid MatchedArgumentBindings where
  mempty = MatchedArgumentBindings [] []

data PreparedFunctionArgument = PreparedFunctionArgument
  { functionSuppliedArgument :: InterpretedValue
  , functionPreparedArgument :: InterpretedValue
  , functionPreparedBindings :: MatchedArgumentBindings
  , functionPreparedSlotValues :: Maybe [InterpretedValue]
  }

-- | The value produced by one invocation and the checked semantic contract
-- which governed that result.  Generic functions may evaluate their codomain
-- per call, so this cannot in general be recovered from the function's static
-- summary after invocation has completed.
data EvaluatedFunctionInvocation = EvaluatedFunctionInvocation
  { functionInvocationValue :: InterpretedValue
  , functionInvocationContract :: Maybe InterpretedValue
  }

data EvaluatedFunction = EvaluatedFunction
  { functionDomain :: InterpretedValue
  , functionCodomain :: InterpretedValue
  , functionSyntax :: Maybe (CompiledTemplateResult InterpretedValue)
  , functionSource :: Maybe FunctionSource
  , functionSourceInputs :: [ScopedDependentDeclaration]
  , functionSignatureSource :: FunctionSource
  , functionPrepare :: Maybe
      (InterpretedValue -> Either InterpretingError PreparedFunctionArgument)
  , functionInvoke :: Maybe
      (EvaluationIdentity
        -> ScopeActivation
        -> PreparedFunctionArgument
        -> Either InterpretingError EvaluatedFunctionInvocation)
  , functionValidatesResult :: Bool
  , functionDependentSum :: Maybe EvaluatedDependentSum
  , functionAttachBlock :: Maybe
      (EvaluatedExpressionBlock -> Either InterpretingError InterpretedValue)
  }

functionSyntaxEquivalent
  :: CompiledTemplateResult InterpretedValue
  -> CompiledTemplateResult InterpretedValue
  -> Bool
functionSyntaxEquivalent left right =
  length leftSegments == length rightSegments
    && and (zipWith equivalentSegment leftSegments rightSegments)
  where
    leftSegments = compiledTemplateResultSegments left
    rightSegments = compiledTemplateResultSegments right
    equivalentSegment
        (CompiledTemplateLiteral leftLiteral)
        (CompiledTemplateLiteral rightLiteral) =
      leftLiteral == rightLiteral
    equivalentSegment
        (CompiledTemplateCapture leftIndex leftSchema leftBound)
        (CompiledTemplateCapture rightIndex rightSchema rightBound) =
      leftIndex == rightIndex
        && equivalent leftSchema rightSchema
        && equivalent leftBound rightBound
    equivalentSegment _ _ = False
    equivalent leftValue rightValue =
      valuesProveEqual leftValue rightValue

evaluatedInputSemantics
  :: ScopedDependentDeclaration
  -> Maybe (Either NonEmptyStringLang (IdentifierExpression Expression), [DeclarationModifier], ValueSemantics)
evaluatedInputSemantics scoped = do
  let binding = scopedDeclarationBinding scoped
  case dependentDeclarationBindingImplementation binding of
    EvaluatedDependentDeclarationImplementation (InterpretedDependentDeclarationValue value) ->
      Just
        ( Right (dependentDeclarationBindingHead binding)
        , dependentDeclarationBindingModifiers binding
        , interpretedSemantics value
        )
    BoundEvaluatedValue names value ->
      Just
        ( Left names
        , dependentDeclarationBindingModifiers binding
        , interpretedSemantics value
        )
    _ -> Nothing

makeFunctionValue :: EvaluatedFunction -> InterpretedValue
makeFunctionValue function =
  makeInterpretedValue functionDatraType
    (FunctionForm function) NoInsertion emptyInterpretedMap
    (SingletonAtlasMapFederation emptyInterpretedMap) NonTotalInterpretedMap
    IndeterminateInterpretedMapLength
    (FunctionSemantics (interpretedSemantics (functionDomain function))
      (interpretedSemantics (functionCodomain function))
      (Just canonicalSource)
      (traverse evaluatedInputSemantics (functionSourceInputs function)))
  where
    canonicalSource = retainedFunctionSource function

-- | A projection closes over the argument and result contracts used to build
-- it. Preserve that evidence when those contracts are equivalent. A changed
-- contract needs its own projections before it can expose those rows.
makeRefinedFunctionValue
  :: InterpretedValue
  -> EvaluatedFunction
  -> EvaluatedFunction
  -> InterpretedValue
makeRefinedFunctionValue source original signature
  | equivalent = preserveDependentSum (preserveNamedView projected)
  | otherwise = refined
  where
    preserveDependentSum value = case interpretedForm value of
      FunctionForm function -> value
        { interpretedStoredForm = FunctionForm function
            { functionDependentSum = dependentSumView source }
        }
      _ -> value
    equivalent =
      same (functionDomain original) (functionDomain signature)
        && same (functionCodomain original) (functionCodomain signature)
    same left right = valuesProveEqual left right
    implementationSource sourceDefinition
      | equivalent = sourceDefinition
      | otherwise = specifyFunctionSource
          sourceDefinition (functionSignatureSource signature)
    refined = (makeFunctionValue signature
      { functionSource = implementationSource <$> functionSource original
      , functionSourceInputs = functionSourceInputs original
      , functionInvoke = functionInvoke original
      , functionAttachBlock = Nothing
      }) { interpretedScopeProtection = interpretedScopeProtection source }
    projected = case interpretedCoalizedMapView source of
      Just view -> attachCoalizedMapView view refined
      Nothing -> refined
    preserveNamedView value =
      value
        { interpretedDependentDeclarationFamily = interpretedDependentDeclarationFamily source
        , interpretedFunctionInverse = interpretedFunctionInverse source
        }

retainedFunctionSource :: EvaluatedFunction -> FunctionSource
retainedFunctionSource function =
  maybe (functionSignatureSource function) id (functionSource function)

-- | Add a declaration's callable syntax without rebuilding the function.
-- Reconstructing through 'makeFunctionValue' would discard auxiliary runtime
-- capabilities such as dependent-sum, map, and specification evidence views.
withFunctionSyntax
  :: CompiledTemplateResult InterpretedValue
  -> InterpretedValue
  -> InterpretedValue
withFunctionSyntax evaluated value =
  case interpretedForm value of
    FunctionForm function -> value
      { interpretedStoredForm = FunctionForm function
          { functionSyntax = Just evaluated }
      }
    _ -> value

makePrimitiveFunctionBody
  :: FunctionSource
  -> (InterpretedValue -> Either InterpretingError InterpretedValue)
  -> InterpretedValue
makePrimitiveFunctionBody source body =
  makeInterpretedValue
    (primitiveDatraType PrimitiveFunctionBodyPrimitive)
    (FunctionForm implementation)
    NoInsertion
    emptyInterpretedMap
    (SingletonAtlasMapFederation emptyInterpretedMap)
    TotalInterpretedMap
    IndeterminateInterpretedMapLength
    (FunctionBodySemantics source)
  where
    implementation = EvaluatedFunction
      { functionDomain = anyTypeValue
      , functionCodomain = anyTypeValue
      , functionSyntax = Nothing
      , functionSource = Just source
      , functionSourceInputs = []
      , functionSignatureSource = source
      , functionPrepare = Nothing
      , functionInvoke = Just $ \_ _ prepared -> do
          value <- body (functionPreparedArgument prepared)
          pure (EvaluatedFunctionInvocation value Nothing)
      , functionValidatesResult = False
      , functionDependentSum = Nothing
      , functionAttachBlock = Nothing
      }

interpretedFunctionBody :: InterpretedValue -> Maybe EvaluatedFunction
interpretedFunctionBody value = case interpretedForm value of
  FunctionForm function -> case datraTypeFamily
      (interpretedDatraType value) of
    PrimitiveTypeFamily PrimitiveFunctionBodyPrimitive ->
      Just function
    _ -> Nothing
  DependentArgumentTypeForm identifier ->
    interpretedFunctionBody (evaluatedIdentifierUnderlying identifier)
  AssignmentForm specification ->
    interpretedFunctionBody (evaluatedSpecificationSourceValue specification)
  SpecificationForm specification ->
    interpretedFunctionBody (evaluatedSpecificationSourceValue specification)
  _ -> Nothing

makeExpressionBlockValue :: ExpressionBlock -> InterpretedValue
makeExpressionBlockValue block = makeEvaluatedExpressionBlockValue
  (makeClosedExpressionBlock block [] [])

-- | The structural block closed over its lexical dependencies for canonical
-- equality, presentation, and scope-independent execution.
data EvaluatedExpressionBlockClosure = EvaluatedExpressionBlockClosure
  { blockClosureSource :: ExpressionBlock
  , blockClosureInputs :: [ScopedDependentDeclaration]
  , blockClosureProviders :: [OpenedDeclarationProvider]
  }

-- | Live lexical origin of a @do ... yield ...@ block. Retained so that
-- execution and function-body attachment preserve exact declaration
-- occurrences, nested scope layers, and lazy capture-schema evaluation without
-- eagerly forcing structural closure collection.
data EvaluatedExpressionBlockOrigin = EvaluatedExpressionBlockOrigin
  { blockOriginDeclarationsScope :: Scope
  , blockOriginResultScope :: Scope
  , blockOriginDeclarations :: [DependentDeclaration Expression Expression]
  , blockOriginYielded :: Expression
  }

-- | Live expression block value combining a lazy structural closure with an
-- optional live lexical origin.
data EvaluatedExpressionBlock = EvaluatedExpressionBlock
  { evaluatedExpressionBlockClosure :: Maybe EvaluatedExpressionBlockClosure
  , evaluatedExpressionBlockOrigin :: Maybe EvaluatedExpressionBlockOrigin
  }

makeClosedExpressionBlock
  :: ExpressionBlock
  -> [ScopedDependentDeclaration]
  -> [OpenedDeclarationProvider]
  -> EvaluatedExpressionBlock
makeClosedExpressionBlock source inputs providers =
  EvaluatedExpressionBlock
    (Just (EvaluatedExpressionBlockClosure source inputs providers))
    Nothing

evaluatedExpressionBlockSource :: EvaluatedExpressionBlock -> Maybe ExpressionBlock
evaluatedExpressionBlockSource =
  fmap blockClosureSource . evaluatedExpressionBlockClosure

evaluatedExpressionBlockInputs :: EvaluatedExpressionBlock -> [ScopedDependentDeclaration]
evaluatedExpressionBlockInputs =
  maybe [] blockClosureInputs . evaluatedExpressionBlockClosure

evaluatedExpressionBlockProviders :: EvaluatedExpressionBlock -> [OpenedDeclarationProvider]
evaluatedExpressionBlockProviders =
  maybe [] blockClosureProviders . evaluatedExpressionBlockClosure

makeEvaluatedExpressionBlockValue :: EvaluatedExpressionBlock -> InterpretedValue
makeEvaluatedExpressionBlockValue block = makeInterpretedValue
  expressionBlockDatraType
  (ExpressionBlockForm block)
  NoInsertion
  emptyInterpretedMap
  (SingletonAtlasMapFederation emptyInterpretedMap)
  TotalInterpretedMap
  DefinedInterpretedMapLength
  blockSemantics
  where
    blockSemantics = case evaluatedExpressionBlockClosure block of
      Nothing -> UnresolvedExpressionBlockSemantics
      Just closure -> ExpressionBlockSemantics
        (blockClosureSource closure)
        (equalityInputs closure)
    equalityInputs closure
      | null (blockClosureProviders closure) =
          traverse evaluatedInputSemantics (blockClosureInputs closure)
      | otherwise = Nothing

-- | The Datra value denoting the family of all closed expression blocks.
-- Source spelling is supplied only when the ordinary @_ExpressionBlock@
-- declaration applies the narrow @val@ capability.
expressionBlockTypeValue :: InterpretedValue
expressionBlockTypeValue = makeInterpretedValue
  expressionBlockDatraType
  ExpressionBlockTypeForm
  NoInsertion
  emptyInterpretedMap
  (SingletonAtlasMapFederation emptyInterpretedMap)
  TotalInterpretedMap
  DefinedInterpretedMapLength
  ExpressionBlockTypeSemantics

interpretedExpressionBlock :: InterpretedValue -> Maybe EvaluatedExpressionBlock
interpretedExpressionBlock value = case interpretedForm value of
  ExpressionBlockForm block -> Just block
  DependentArgumentTypeForm identifier ->
    interpretedExpressionBlock (evaluatedIdentifierUnderlying identifier)
  AssignmentForm specification ->
    interpretedExpressionBlock (evaluatedSpecificationSourceValue specification)
  SpecificationForm specification ->
    interpretedExpressionBlock (evaluatedSpecificationSourceValue specification)
  _ -> Nothing

makeDeclarationExpressionValue
  :: DependentDeclaration Expression Expression
  -> InterpretedValue
makeDeclarationExpressionValue declaration =
  makeInterpretedValue
    declarationExpressionDatraType
    (DeclarationExpressionForm declaration)
    NoInsertion
    emptyInterpretedMap
    (SingletonAtlasMapFederation emptyInterpretedMap)
    TotalInterpretedMap
    DefinedInterpretedMapLength
    (DeclarationExpressionSemantics declaration)

-- | The Datra value denoting the family of all declaration expressions.
declarationExpressionTypeValue :: InterpretedValue
declarationExpressionTypeValue = makeInterpretedValue
  declarationExpressionDatraType
  DeclarationExpressionTypeForm
  NoInsertion
  emptyInterpretedMap
  (SingletonAtlasMapFederation emptyInterpretedMap)
  NonTotalInterpretedMap
  IndeterminateInterpretedMapLength
  DeclarationExpressionTypeSemantics

interpretedDeclarationExpression
  :: InterpretedValue
  -> Maybe (DependentDeclaration Expression Expression)
interpretedDeclarationExpression value = case interpretedForm value of
  DeclarationExpressionForm declaration -> Just declaration
  DependentArgumentTypeForm identifier ->
    interpretedDeclarationExpression (evaluatedIdentifierUnderlying identifier)
  AssignmentForm specification ->
    interpretedDeclarationExpression (evaluatedSpecificationSourceValue specification)
  SpecificationForm specification ->
    interpretedDeclarationExpression (evaluatedSpecificationSourceValue specification)
  _ -> Nothing

makeDependentDeclarationBranchValue
  :: EvaluatedDependentDeclarationBranch
  -> InterpretedValue
makeDependentDeclarationBranchValue branch =
  case evaluatedDependentDeclarationBranchImplementation branch of
    InterpretedDependentDeclarationValue value -> value
      { interpretedDependentDeclarationApplication = Just
          (ApplyInterpretedDeclarationBranch value)
      }
    NativeDependentDeclarationHook hook ->
      (makeInterpretedValue
        structuralDatraType MapForm NoInsertion emptyInterpretedMap
        (SingletonAtlasMapFederation emptyInterpretedMap) NonTotalInterpretedMap
        IndeterminateInterpretedMapLength
        (nativeDependentDeclarationBranchSemantics hook branch))
          { interpretedDependentDeclarationApplication = Just
              (InvokeNativeDeclarationBranch
                (evaluatedDependentDeclarationBranchCaptures branch)
                hook)
          }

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

interpretedFunction :: InterpretedValue -> Maybe EvaluatedFunction
interpretedFunction value = case interpretedForm value of
  FunctionForm function -> Just function
  _ -> Nothing

callableFunction :: InterpretedValue -> Maybe EvaluatedFunction
callableFunction value = case interpretedForm value of
  DependentArgumentTypeForm identifier -> callableFunction (evaluatedIdentifierUnderlying identifier)
  AssignmentForm specification -> callableFunction (evaluatedSpecificationSourceValue specification)
  SpecificationForm specification -> callableFunction (evaluatedSpecificationSourceValue specification)
  _ -> interpretedFunction value

functionSignature :: InterpretedValue -> Maybe (InterpretedValue, InterpretedValue)
functionSignature value = (\function -> (functionDomain function, functionCodomain function)) <$> callableFunction value

functionAlternatives :: InterpretedValue -> [EvaluatedFunction]
functionAlternatives value = case interpretedForm value of
  EitherForm alternatives -> functionAlternatives (evaluatedEitherLeft alternatives) <> functionAlternatives (evaluatedEitherRight alternatives)
  DependentArgumentTypeForm identifier -> functionAlternatives (evaluatedIdentifierUnderlying identifier)
  AssignmentForm specification -> functionAlternatives (evaluatedSpecificationSourceValue specification)
  SpecificationForm specification -> functionAlternatives (evaluatedSpecificationSourceValue specification)
  FunctionForm function -> [function]
  _ -> []

-- | True only when every branch of the value is callable.  Merely finding a
-- function somewhere inside an Either is not enough: mixed federations still
-- use ordinary structural specification and subfederation rules.
isFunctionFamily :: InterpretedValue -> Bool
isFunctionFamily value =
  case interpretedForm value of
    EitherForm alternatives ->
      isFunctionFamily (evaluatedEitherLeft alternatives)
        && isFunctionFamily (evaluatedEitherRight alternatives)
    DependentArgumentTypeForm identifier ->
      isFunctionFamily (evaluatedIdentifierUnderlying identifier)
    AssignmentForm specification ->
      isFunctionFamily (evaluatedSpecificationSourceValue specification)
    SpecificationForm specification ->
      isFunctionFamily (evaluatedSpecificationSourceValue specification)
    FunctionForm _ -> True
    _ -> False

primitiveTypeValue :: PrimitiveType -> InterpretedValue
primitiveTypeValue kind = makeInterpretedValue
  (primitiveDatraType kind)
  (PrimitiveTypeForm kind) NoInsertion emptyInterpretedMap
  (SingletonAtlasMapFederation emptyInterpretedMap) NonTotalInterpretedMap
  IndeterminateInterpretedMapLength (PrimitiveTypeSemantics kind)

anyTypeValue, ordinalTypeValue, rangeTypeValue, valuedRangeTypeValue :: InterpretedValue
anyTypeValue = primitiveTypeValue AnyPrimitive
ordinalTypeValue = primitiveTypeValue OrdinalPrimitive
rangeTypeValue = rangePrimitiveTypeValue IntegerRangeKind
valuedRangeTypeValue = rangePrimitiveTypeValue ValuedIntegerRangeKind

rangePrimitiveTypeValue :: IntegerRangeKind -> InterpretedValue
rangePrimitiveTypeValue = primitiveTypeValue . RangePrimitive

syntaxCategoryTypeValue :: SyntaxCategory -> InterpretedValue
syntaxCategoryTypeValue = primitiveTypeValue . SyntaxPrimitive

data ValueForm
  = NeverForm
  | PrimitiveTypeForm PrimitiveType
  | FunctionForm EvaluatedFunction
  | ExpressionBlockForm EvaluatedExpressionBlock
  | ExpressionBlockTypeForm
  | DeclarationExpressionForm (DependentDeclaration Expression Expression)
  | DeclarationExpressionTypeForm
  | ExplicitForm EvaluatedExplicit
  | IntegerForm Integer
  | IntegerLimitForm IntegerLimit
  | BooleanForm DatraBoolean
  | NothingForm
  | FormulationForm SomeSuperEllipsis
  | RangeForm EvaluatedRange
  | NaturalRangeForm EvaluatedNaturalRange
  | ValuedNaturalRangeForm EvaluatedValuedNaturalRange
  | IntegerRangeForm EvaluatedIntegerRange
  | ValuedIntegerRangeForm EvaluatedValuedIntegerRange
  | EitherForm EvaluatedEither
  | ArgumentativeMapForm [InterpretedValue] InterpretedValue
  | SkipForm InterpretedValue
  | FederationSpecificationForm
      InterpretedValue InterpretedValue [InterpretedValue]
  | RangeConcatenationForm
      [EvaluatedRange]
      (Maybe (InterpretedValue, InterpretedValue))
  | NonEmptyStringForm NonEmptyDatraString
  | StringFederationForm StringLang
  | StringTemplateForm (CompiledStringTemplate InterpretedValue)
  | IdentifierExpressionForm NonEmptyDatraString
  | IdentifierFederationForm NonEmptyStringLang
  | SpecificationForm EvaluatedSpecification
  | AssignmentForm EvaluatedSpecification
  | DependentArgumentTypeForm EvaluatedDependentArgumentType
  | DependentSumForm EvaluatedDependentSum
  | CoalizationForm InterpretedValue
  | SequentialMapForm
  | ExpansionMapForm InterpretedValue InterpretedValue
  | ConcatenatedMapForm InterpretedValue InterpretedValue
  | MapForm

-- | Source presentation is an explicit capability, independent of semantic
-- identity. A value can be presented either by the simple identifier supplied
-- by a non-@rule@ declaration or by normalized Datra syntax. Values without
-- either capability are not renderable.
data ValuePresentation
  = DeclarationPresentation SimpleIdentifierString
  | ASTPresentation Expression
  deriving (Eq, Show)

data InsertionCapability
  = NoInsertion
  | ValidInsertion SomeSuperEllipsisInsertion
  | RejectedInsertion Range.SuperEllipsisRangeConcatError

data InterpretedMap = InterpretedMap
  { interpretedMapPageCardinality :: Natural
  , interpretedMapFinalValues :: OrdinalOrderedValues InterpretedValue
  , interpretedMapCheckedValueAt
      :: Ordinal -> Either InterpretingError (Maybe InterpretedValue)
  , interpretedMapComponents :: [ValueSemantics]
  }

-- | One materialized member of a named namespace. Visibility and canonical
-- declaration status belong to the member rather than being rediscovered by
-- inspecting its rendered value.
data NamedMember = NamedMember
  { namedMemberName :: String
  , namedMemberValue :: InterpretedValue
  }

-- | One evaluated dependency slot shared by dependent declarations and the
-- dependent-argument schema compiler. The target remains the semantic type;
-- its positional domain is derived once and retained as evidence.
data PreparedDependentSlot = PreparedDependentSlot
  { preparedDependentSlotHead :: Maybe (IdentifierExpression Expression)
  , preparedDependentSlotOptional :: !Bool
  , preparedDependentSlotName :: Maybe BinderName
  , preparedDependentSlotTarget :: InterpretedValue
  , preparedDependentSlotPositionalDomain :: InterpretedValue
  }

data PreparedDependentDeclaration
  = LiteralDeclarationBranch !NonEmptyDatraString
  | ParameterizedDeclarationBranch
      (NonEmpty PreparedDependentSlot)
      (CompiledStringTemplate InterpretedValue)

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

-- | One element of the common source C of a dependent declaration: the
-- selected alternative ordinal (0-based in written order), its prepared
-- branch, and the validated capture tuple in written slot order.
data DeclarationSourceWitness = DeclarationSourceWitness
  { sourceWitnessBranchOrdinal :: Natural
  , sourceWitnessBranch :: PreparedDependentDeclaration
  , sourceWitnessValues :: [InterpretedValue]
  }

decideSourceWitnessEquality
  :: DeclarationSourceWitness
  -> DeclarationSourceWitness
  -> Decision ()
decideSourceWitnessEquality left right
  | sourceWitnessBranchOrdinal left /= sourceWitnessBranchOrdinal right =
      DecisionRefuted
  | length (sourceWitnessValues left) /= length (sourceWitnessValues right) =
      DecisionRefuted
  | otherwise =
      mapDecision (const ())
        (decideAll (zipWith decideValueEquality
          (sourceWitnessValues left)
          (sourceWitnessValues right)))

data ValueImageCollision = ValueImageCollision
  { collisionWitnesses :: Maybe (DeclarationSourceWitness, DeclarationSourceWitness)
  , collisionValue :: Maybe InterpretedValue
  }

data ValueImageProofDecision
  = ValueImageProved DeclarationValueImage
  | ValueImageRefutedCollision ValueImageCollision
  | ValueImageUndecided

data SuperEllipsisRangeKind
  = BoundedSuperEllipsisRange
  | PlusSuperEllipsisRange
  | MinusSuperEllipsisRange
  deriving (Eq)

-- | Temporary identities for primitive constructors not yet owned by stdlib
-- declarations. Migrating a constructor to a @val@ declaration replaces its
-- key with 'DeclarationInsertionId'.
data PrimitiveInsertionKey
  = SuperEllipsisRangeInsertionKey RangeAccessPolicy SuperEllipsisRangeKind
  | ParseNaturalInsertionKey
  | DeclarationModifierInsertionKey DeclarationModifier
  | IntegerRangeInsertionKey IntegerRangeKind
  deriving (Eq)

data InsertionIdentity
  = DeclarationInsertionId DeclarationOccurrence
  | FunctionInsertionId EvaluationIdentity
  | PrimitiveInsertionId PrimitiveInsertionKey
  deriving (Eq)

-- | Executable inverse capability carried by an injective function or
-- primitive constructor. Composing through this interface lets ad-hoc
-- primitives and stdlib-owned @val@ host hooks share one injectivity pipeline.
data FunctionInverseEvidence = FunctionInverseEvidence
  { inverseInsertionId :: InsertionIdentity
  , inverseCodomain :: InterpretedValue
  , inverseRecoverInput
      :: InterpretedValue
      -> Either InterpretingError (Decision InterpretedValue)
  , inverseApplyInput
      :: InterpretedValue
      -> Either InterpretingError InterpretedValue
  }

-- | Lazy inverse proof carried by a function value. Ordinary non-@val@ calls
-- never force it; canonical @val@ declarations and composed inverse proofs
-- demand it and inherit concrete counterexamples directly.
data FunctionInverseProof
  = FunctionInverseProved FunctionInverseEvidence
  | FunctionInverseRefuted (Maybe (InterpretedValue, InterpretedValue)) (Maybe InterpretedValue)
  | FunctionInverseUndecidable

-- | Value-image descriptor reused by pairwise disjointness proofs. Images are
-- direct Datra federations, positional tuple products of descriptors, or
-- injective pushforwards of a preimage.
data ValueImageDescriptor
  = FederationValueImage InterpretedValue
  | ProductValueImage [ValueImageDescriptor]
  | PushforwardValueImage
      { pushforwardInsertion :: FunctionInverseEvidence
      , pushforwardPreimage :: ValueImageDescriptor
      }

-- | Proved inverse for the implementation map value : C -> V of a canonical
-- value declaration.
data DeclarationValueImage = DeclarationValueImage
  { recoverValueImageMember
      :: InterpretedValue
      -> Either InterpretingError (Decision DeclarationSourceWitness)
  , finiteValueImageEntries :: Maybe [(DeclarationSourceWitness, InterpretedValue)]
  , valueImageDescriptors :: [ValueImageDescriptor]
  }

-- | Paired name and value inverses over the same source C for a complete
-- @val@ declaration. Canonical presentation and recovery are their
-- composition.
data DeclarationCanonicalEvidence = DeclarationCanonicalEvidence
  { canonicalOccurrence :: DeclarationOccurrence
  , canonicalNameEvidence :: DeclarationNameEvidence
  , canonicalValueImage :: DeclarationValueImage
  , canonicalEvaluateWitness
      :: DeclarationSourceWitness
      -> Either InterpretingError InterpretedValue
  }

-- | Concrete canonical-value witness attached when a @val@ declaration
-- produces a value. Its source name is projected lazily on presentation demand.
data DeclarationCanonicalWitness = DeclarationCanonicalWitness
  { canonicalWitnessOccurrence :: DeclarationOccurrence
  , canonicalWitnessSource :: DeclarationSourceWitness
  , canonicalWitnessName :: Either InterpretingError SimpleIdentifierString
  }

type DeclarationNameSelector = String
  -> Either InterpretingError (Maybe DeclarationSourceWitness)

-- | Projections and the name inverse share the prepared branches. Each branch
-- stays individually lazy so selecting one branch or projecting a single
-- descriptor never forces sibling branches.
data DeclarationNameEvidence = DeclarationNameEvidence
  { declarationNameSelector :: DeclarationNameSelector
  , declarationPreparedBranches :: [Either InterpretingError PreparedDependentDeclaration]
  , declarationCanonicalEvidence :: Maybe (Either InterpretingError DeclarationCanonicalEvidence)
  }

data EvaluatedDependentDeclarationImplementation
  = InterpretedDependentDeclarationValue InterpretedValue
  | NativeDependentDeclarationHook NativeDeclarationHook

type EvaluatedDependentDeclaration =
  DependentDeclaration Expression EvaluatedDependentDeclarationImplementation

-- | One declaration branch after its capture schemas have been evaluated.
-- This is attached only to the callable produced for that branch. Complete
-- declaration families remain a separate value capability.
data EvaluatedDependentDeclarationBranch = EvaluatedDependentDeclarationBranch
  { evaluatedDependentDeclarationBranchTemplate
      :: CompiledTemplateResult InterpretedValue
  , evaluatedDependentDeclarationBranchCaptures
      :: [PreparedDependentSlot]
  , evaluatedDependentDeclarationBranchImplementation
      :: EvaluatedDependentDeclarationImplementation
  }

data DependentDeclarationBranchApplication
  = ApplyInterpretedDeclarationBranch InterpretedValue
  | InvokeNativeDeclarationBranch
      [PreparedDependentSlot]
      NativeDeclarationHook

-- | A scope owns the declaration layers and runtime authority active at one
-- lexical point. Syntax visibility uses the same layers.
data Scope = Scope
  { scopeDependentDeclarationLayers :: [DependentDeclarationLayer]
  , scopeRetainedDeclarationProviders :: [OpenedDeclarationProvider]
  , scopeActivation :: ScopeActivation
  , scopeNextDeclarationSlot :: Natural
  , scopeHandoff :: Maybe ScopeHandoff
  }

data ScopeHandoff = ScopeHandoff
  { scopeHandoffReceiver :: ScopeActivation
  , scopeHandoffPolicyDecision
      :: ScopeProtectionPolicy -> ScopeHandoffDecision
  }

-- | Source and evaluator-created declarations differ only in how their
-- selected implementation is materialized. A source declaration permanently
-- retains its expression; evaluation never overwrites it with a cached value.
data DependentDeclarationImplementation
  = SourceDependentDeclarationImplementation Expression
  | EvaluatedDependentDeclarationImplementation
      EvaluatedDependentDeclarationImplementation
  | BoundEvaluatedValue NonEmptyStringLang InterpretedValue
  | ContextualSurfaceBinding ContextualRole (Either InterpretingError InterpretedValue)
  | DeclarationCaptureParameter
  | BoundDeclarationSyntax NonEmptyStringLang Scope Expression

-- | The head, modifiers, and implementation carried by a declaration.
data DependentDeclarationBinding = DependentDeclarationBinding
  { dependentDeclarationBindingHead :: IdentifierExpression Expression
  , dependentDeclarationBindingModifiers :: [DeclarationModifier]
  , dependentDeclarationBindingImplementation
      :: DependentDeclarationImplementation
  }

-- | A slot allocated in the owner's lexical activation.
data DeclarationOccurrence = DeclarationOccurrence DynamicScopeLabel Natural
  deriving (Eq)

-- | A declaration occurrence closes one binding over the ordinary and family
-- scopes at its lexical position. There are no runtime-singleton or projected
-- namespace constructors.
data ScopedDependentDeclaration = ScopedDependentDeclaration
  { scopedDeclarationOccurrence :: DeclarationOccurrence
  , scopedDeclarationCapturedScope :: Scope
  , scopedDeclarationBinding :: DependentDeclarationBinding
  }

data DeclarationLayerImportPolicy
  = PreferentialImport
  | StrictImport
  deriving (Eq)

data DependentDeclarationLayerContent
  = DeclarationGroupLayer DeclarationGroup
  | ValueNamespaceLayer NamedNamespace

data DependentDeclarationLayer
  = LocalDeclarationLayer DeclarationGroup
  | OpenedProviderLayer EvaluationIdentity DeclarationGroup
  | ImportedLayer DeclarationLayerImportPolicy DependentDeclarationLayerContent

data OpenedDeclarationProvider = OpenedDeclarationProvider
  { openedDeclarationProviderIdentity :: EvaluationIdentity
  , openedDeclarationProviderGroup :: DeclarationGroup
  }

-- | Admission proves disjointness for this group and retains each member's
-- inverse. Published or assembled groups remain unchecked until admitted.
data DeclarationGroup
  = UncheckedDeclarations [ScopedDependentDeclaration]
  | AdmittedDeclarations [(ScopedDependentDeclaration, DeclarationNameEvidence)]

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

-- | Pure value-level or declaration-level named namespace. 'namedNamespaceKeyDomain'
-- provides O(|k|) refutation before demanding payloads; 'namedNamespaceSelectMember'
-- establishes membership and collision before forcing member values, returning
-- unwrapped payloads at every leaf.
data NamedNamespace = NamedNamespace
  { namedNamespaceKeyDomain :: StringLang
  , namedNamespaceSelectMember
      :: String -> Either InterpretingError (Maybe (Either InterpretingError NamedMember))
  }

-- | Ordinal-indexed projection of named members used only by enumerable families.
data OrdinalMemberProjection = OrdinalMemberProjection
  { ordinalMemberOrderType :: Ordinal
  , ordinalMemberAt :: Ordinal -> Either InterpretingError (Maybe NamedMember)
  }

-- | Enumeration capability attached only to enumerable families (declaration frames,
-- generic-mapped bounds, and tuple-evidenced dependent-sum elements).
data DeclarationFamilyEnumeration = DeclarationFamilyEnumeration
  { familyCollectionProjection :: Either InterpretingError OrdinalMemberProjection
  , familyOrdinalProjection
      :: Either InterpretingError (Either InterpretingError OrdinalMemberProjection)
  }

-- | Single namespace authority on 'InterpretedValue', separating lexical
-- declaration groups, O(|k|)-guarded named member lookup, and optional
-- ordinal enumeration.
data DependentDeclarationFamily = DependentDeclarationFamily
  { dependentDeclarationFamilyDeclarations :: Maybe DeclarationGroup
  , dependentDeclarationFamilyNamespace :: NamedNamespace
  , dependentDeclarationFamilyEnumeration :: Maybe DeclarationFamilyEnumeration
  }

emptyNamedNamespace :: NamedNamespace
emptyNamedNamespace = NamedNamespace langEmpty (const (Right Nothing))

valueDeclarationFamily :: NamedNamespace -> DependentDeclarationFamily
valueDeclarationFamily ns = DependentDeclarationFamily Nothing ns Nothing

emptyDependentDeclarationFamily :: DependentDeclarationFamily
emptyDependentDeclarationFamily = valueDeclarationFamily emptyNamedNamespace

keyInDomain :: StringLang -> String -> Bool
keyInDomain domain key = case fromCharString key of
  Right (Just candidate) -> langMember domain (Just candidate) /= DecisionRefuted
  _ -> False

singletonNamedNamespace
  :: StringLang
  -> (String -> Either InterpretingError NamedMember)
  -> NamedNamespace
singletonNamedNamespace domain select = NamedNamespace domain $ \key ->
  if keyInDomain domain key
    then Right (Just (select key))
    else Right Nothing

appendNamedNamespaces :: NamedNamespace -> NamedNamespace -> NamedNamespace
appendNamedNamespaces left right = NamedNamespace domain select
  where
    domain = langUnion [namedNamespaceKeyDomain left, namedNamespaceKeyDomain right]
    select key
      | not (keyInDomain domain key) = Right Nothing
      | otherwise = do
          l <- namedNamespaceSelectMember left key
          r <- namedNamespaceSelectMember right key
          case (l, r) of
            (Nothing, m) -> Right m
            (m, Nothing) -> Right m
            (Just _, Just _) -> Left (OverlappingNames (NameOverlap (Just key) Nothing))

appendDependentDeclarationFamilies
  :: [Maybe DependentDeclarationFamily]
  -> Maybe DependentDeclarationFamily
appendDependentDeclarationFamilies families =
  case [dependentDeclarationFamilyNamespace f | Just f <- families] of
    [] -> Nothing
    first : rest -> Just (valueDeclarationFamily (Foldable.foldl' appendNamedNamespaces first rest))

unionNamedNamespaces
  :: ([InterpretedValue] -> Either InterpretingError InterpretedValue)
  -> NamedNamespace
  -> NamedNamespace
  -> NamedNamespace
unionNamedNamespaces combine left right = NamedNamespace domain select
  where
    domain = langUnion [namedNamespaceKeyDomain left, namedNamespaceKeyDomain right]
    select key
      | not (keyInDomain domain key) = Right Nothing
      | otherwise = do
          l <- namedNamespaceSelectMember left key
          r <- namedNamespaceSelectMember right key
          case (l, r) of
            (Nothing, m) -> Right m
            (m, Nothing) -> Right m
            (Just lDemand, Just rDemand) -> Right $ Just $ do
              lv <- lDemand
              rv <- rDemand
              NamedMember key <$> combine [namedMemberValue lv, namedMemberValue rv]

unionDependentDeclarationFamilies
  :: ([InterpretedValue] -> Either InterpretingError InterpretedValue)
  -> [Maybe DependentDeclarationFamily]
  -> Maybe DependentDeclarationFamily
unionDependentDeclarationFamilies combine families =
  case [dependentDeclarationFamilyNamespace f | Just f <- families] of
    [] -> Nothing
    first : rest ->
      Just (valueDeclarationFamily (Foldable.foldl' (unionNamedNamespaces combine) first rest))

-- | An argumentative-map specification records which ordered target alternative
-- matched this source. Fiber access and named projection follow that alternative.
specificationTargetPresentation
  :: InterpretedValue
  -> EvaluatedAtlasMapFederationMember
  -> InterpretedValue
specificationTargetPresentation target member =
  case (interpretedForm target, member) of
    (ArgumentativeMapForm _ underlying, EvaluatedArgumentativeMapMember _ selected) ->
      selectedAlternative underlying selected
    (ArgumentativeMapForm _ underlying, _) -> selectedAlternative underlying member
    _ -> target
  where
    selectedAlternative value witness =
      case (interpretedForm value, witness) of
        (EitherForm alternatives, EvaluatedEitherMember side selected) ->
          selectedAlternative
            (case side of
              DatraFalse -> evaluatedEitherLeft alternatives
              DatraTrue -> evaluatedEitherRight alternatives)
            selected
        _ -> value

specifyDependentDeclarationFamily
  :: (InterpretedValue -> InterpretedValue -> Either InterpretingError InterpretedValue)
  -> InterpretedValue
  -> InterpretedValue
  -> EvaluatedAtlasMapFederationMember
  -> Maybe DependentDeclarationFamily
specifyDependentDeclarationFamily specify sourceValue target member =
  case (mSourceNs, mTargetNs) of
    (Nothing, Nothing) -> Nothing
    _ -> Just (valueDeclarationFamily (NamedNamespace domain select))
  where
    targetPresentation = specificationTargetPresentation target member
    mSourceNs = dependentDeclarationFamilyNamespace <$> interpretedDependentDeclarationFamily sourceValue
    mTargetNs = targetNamespaceOf targetPresentation
    domain = langUnion (catMaybes [namedNamespaceKeyDomain <$> mSourceNs, namedNamespaceKeyDomain <$> mTargetNs])
    targetMap = interpretedMap targetPresentation
    sourceMap = interpretedMap sourceValue

    -- An assignment target (e.g. @a : Nat := 2@) specifies against its type
    -- annotation (@a : Nat@), not its default value (@2 ~> Nat@).
    targetNamespaceOf val = case interpretedForm val of
      AssignmentForm spec -> targetNamespaceOf (evaluatedSpecificationTarget spec)
      _ -> dependentDeclarationFamilyNamespace <$> interpretedDependentDeclarationFamily val

    select key
      | not (keyInDomain domain key) = Right Nothing
      | otherwise = do
          src <- maybe (Right Nothing) (`namedNamespaceSelectMember` key) mSourceNs
          tgt <- maybe (Right Nothing) (`namedNamespaceSelectMember` key) mTargetNs
          case (src, tgt) of
            (Just sDemand, Just tDemand) ->
              Right $ Just $ do
                s <- sDemand
                t <- tDemand
                NamedMember key <$> specify (namedMemberValue s) (namedMemberValue t)
            (Just sDemand, Nothing) -> Right (Just sDemand)
            (Nothing, Just _) -> selectPositional key
            (Nothing, Nothing) -> Right Nothing

    selectPositional key =
      case naturalAtOrdinal (interpretedMapFinalOrderType targetMap) of
        Nothing -> Right Nothing
        Just count -> do
          matches <- concat <$> traverse (matchSlot key) (naturalsBelow count)
          case matches of
            [] -> Right Nothing
            [(index, tDemand)] -> Right $ Just $ do
              sField <- interpretedMapValueAtChecked sourceMap (finiteOrdinal index)
                >>= maybe (Left (UnknownIdentifier key)) Right
              tMember <- tDemand
              NamedMember key <$> specify sField (namedMemberValue tMember)
            _ -> Left (OverlappingNames (NameOverlap (Just key) Nothing))

    matchSlot key index = do
      mField <- interpretedMapValueAtChecked targetMap (finiteOrdinal index)
      case mField >>= targetNamespaceOf of
        Nothing -> Right []
        Just fieldNs -> do
          matched <- namedNamespaceSelectMember fieldNs key
          pure [(index, demand) | Just demand <- [matched]]

emptyOrdinalMemberProjection :: OrdinalMemberProjection
emptyOrdinalMemberProjection = OrdinalMemberProjection (finiteOrdinal 0) (const (Right Nothing))

appendOrdinalMemberPair
  :: OrdinalMemberProjection
  -> OrdinalMemberProjection
  -> OrdinalMemberProjection
appendOrdinalMemberPair left right = OrdinalMemberProjection
  (addOrdinals leftOrder (ordinalMemberOrderType right)) memberAt
  where
    leftOrder = ordinalMemberOrderType left
    memberAt position
      | position `ordinalLT` leftOrder = ordinalMemberAt left position
      | otherwise = case subtractOrdinal leftOrder position of
          Just relative -> ordinalMemberAt right relative
          Nothing -> Right Nothing

appendOrdinalMemberProjections :: [OrdinalMemberProjection] -> OrdinalMemberProjection
appendOrdinalMemberProjections [] = emptyOrdinalMemberProjection
appendOrdinalMemberProjections (first : rest) = Foldable.foldl' appendOrdinalMemberPair first rest

appendOrdinalMemberAvailability
  :: [Either InterpretingError (Either InterpretingError OrdinalMemberProjection)]
  -> Either InterpretingError (Either InterpretingError OrdinalMemberProjection)
appendOrdinalMemberAvailability = foldr step (Right (Right emptyOrdinalMemberProjection))
  where
    step left right = do
      l <- left
      case l of
        Left unavailable -> Right (Left unavailable)
        Right lp -> do
          r <- right
          case r of
            Left unavailable -> Right (Left unavailable)
            Right rp -> Right (Right (appendOrdinalMemberPair lp rp))

coalizePreferredEnumeration
  :: DependentDeclarationFamily
  -> DeclarationFamilyEnumeration
  -> Either InterpretingError InterpretedValue
coalizePreferredEnumeration family enumeration = do
  ordinal <- familyOrdinalProjection enumeration
  chosen <- case ordinal of
    Right projection -> pure projection
    Left _ -> familyCollectionProjection enumeration
  let normalized = foliageOrdinalProjection chosen
  pure $ withDependentDeclarationFamily family $
    makeCheckedLazyMapValue
      (ordinalMemberOrderType normalized)
      (fmap (fmap namedMemberValue) . ordinalMemberAt normalized)

foliageOrdinalProjection :: OrdinalMemberProjection -> OrdinalMemberProjection
foliageOrdinalProjection source =
  case naturalAtOrdinal sourceOrder of
    Just _ -> source
    Nothing -> OrdinalMemberProjection omega memberAt
  where
    sourceOrder = ordinalMemberOrderType source
    traversal = foliageMap sourceOrder
    memberAt position = case naturalAtOrdinal position of
      Nothing -> Right Nothing
      Just rank -> case foliageMapPositionAt traversal rank of
        Just sourcePosition -> ordinalMemberAt source sourcePosition
        Nothing -> Right Nothing

-- | Primitive Atlas-map federation kinds understood by the interpreter.
data InterpretedAtlasMapFederationPrimitive
  = NaturalRangeAtlasMapFederation EvaluatedNaturalRange
  | ValuedNaturalRangeAtlasMapFederation EvaluatedValuedNaturalRange
  | IntegerRangeAtlasMapFederation EvaluatedIntegerRange
  | ValuedIntegerRangeAtlasMapFederation EvaluatedValuedIntegerRange
  | EitherAtlasMapFederation EvaluatedEither
  | DependentArgumentTypeAtlasMapFederation EvaluatedDependentArgumentType

type InterpretedAtlasMapFederation =
  AtlasMapFederationExpression
    InterpretedAtlasMapFederationPrimitive
    InterpretedMap

data InterpretedValue = InterpretedValue
  { interpretedDatraType :: DatraType
  , interpretedStoredForm :: ValueForm
  , interpretedInsertionCapability :: InsertionCapability
  , interpretedMap :: InterpretedMap
  , interpretedAtlasMapFederation :: InterpretedAtlasMapFederation
  , interpretedTotalAtlasMap :: Maybe InterpretedTotalAtlasMap
  , interpretedLengthable :: Maybe Lengthable
  , interpretedSemantics :: ValueSemantics
  , interpretedIntegerRangeDescription :: Maybe IntegerRangeDescription
  , interpretedCanonicalValueWitness :: Maybe DeclarationCanonicalWitness
  , interpretedFunctionInverse :: Maybe (Either InterpretingError FunctionInverseProof)
  , interpretedScopeProtection :: Maybe ScopeProtection
  , interpretedSpecificationTargetEvidence :: Maybe InterpretedValue
  , interpretedOrderedAtlasMapView
      :: Maybe (OrdinalOrderedValues (Either InterpretingError InterpretedValue))
  , interpretedCoalizedMapView :: Maybe CoalizedMapView
  , interpretedDependentDeclarationFamily
      :: Maybe DependentDeclarationFamily
  , interpretedDependentDeclarationApplication
      :: Maybe DependentDeclarationBranchApplication
  }

newtype DynamicScopeLabel = DynamicScopeLabel EvaluationIdentity
  deriving (Eq, Ord, Show)

-- | Runtime identity for one active lexical-scope chain. Identity is supplied
-- by the evaluator's deterministic occurrence path; activation itself owns no
-- mutable allocator.
data ScopeActivation = ScopeActivation
  { scopeActivationLabel :: DynamicScopeLabel
  , scopeActivationParent :: Maybe ScopeActivation
  }

data ScopeProtectionPolicy
  = GenericExistentialProtection
  deriving (Eq, Ord, Show)

data ScopeProtection = ScopeProtection
  { scopeProtectionLabel :: DynamicScopeLabel
  , scopeProtectionPolicies :: NonEmpty ScopeProtectionPolicy
  }
  deriving (Eq, Show)

data InterpretedValueTotality = TotalInterpretedMap | NonTotalInterpretedMap

-- | Evidence that a value's final Atlas page has a semantically meaningful
-- order type. This is distinct from map totality: lazy maps have a known
-- length, while function and template placeholder maps do not.
newtype Lengthable = Lengthable
  { lengthableOrderType :: Ordinal }

data InterpretedValueLength
  = DefinedInterpretedMapLength
  | IndeterminateInterpretedMapLength

makeInterpretedValue
  :: DatraType
  -> ValueForm
  -> InsertionCapability
  -> InterpretedMap
  -> InterpretedAtlasMapFederation
  -> InterpretedValueTotality
  -> InterpretedValueLength
  -> ValueSemantics
  -> InterpretedValue
makeInterpretedValue datraType form capability valueMap federation totality
    lengthCapability semantics =
  InterpretedValue
    { interpretedDatraType = datraType
    , interpretedStoredForm = form
    , interpretedInsertionCapability = capability
    , interpretedMap = valueMap
    , interpretedAtlasMapFederation = federation
    , interpretedTotalAtlasMap =
        case totality of
          TotalInterpretedMap -> Just (InterpretedTotalAtlasMap valueMap)
          NonTotalInterpretedMap -> Nothing
    , interpretedLengthable = case lengthCapability of
        DefinedInterpretedMapLength ->
          Just (Lengthable (interpretedMapFinalOrderType valueMap))
        IndeterminateInterpretedMapLength -> Nothing
    , interpretedSemantics = semantics
    , interpretedIntegerRangeDescription = Nothing
    , interpretedCanonicalValueWitness = Nothing
    , interpretedFunctionInverse = Nothing
    , interpretedScopeProtection = Nothing
    , interpretedSpecificationTargetEvidence = Nothing
    , interpretedOrderedAtlasMapView = Nothing
    , interpretedCoalizedMapView = Nothing
    , interpretedDependentDeclarationFamily = Nothing
    , interpretedDependentDeclarationApplication = Nothing
    }

interpretedForm :: InterpretedValue -> ValueForm
interpretedForm = interpretedStoredForm

mapEitherAlternatives
  :: (InterpretedValue -> InterpretedValue)
  -> InterpretedValue
  -> Maybe InterpretedValue
mapEitherAlternatives operation value =
  case interpretedForm value of
    EitherForm alternatives -> Just (value
      { interpretedStoredForm = EitherForm alternatives
        { evaluatedEitherLeft = operation (evaluatedEitherLeft alternatives)
        , evaluatedEitherRight = operation (evaluatedEitherRight alternatives)
        }
      })
    _ -> Nothing

dependentDeclarationBranchApplication
  :: InterpretedValue
  -> Maybe DependentDeclarationBranchApplication
dependentDeclarationBranchApplication =
  interpretedDependentDeclarationApplication

withDependentDeclarationFamily
  :: DependentDeclarationFamily
  -> InterpretedValue
  -> InterpretedValue
withDependentDeclarationFamily family value = value
  { interpretedDependentDeclarationFamily = Just family }

interpretedStringTemplate
  :: InterpretedValue
  -> Maybe (CompiledStringTemplate InterpretedValue)
interpretedStringTemplate value = case interpretedForm value of
  StringTemplateForm template -> Just template
  _ -> Nothing

neverValue :: InterpretedValue
neverValue =
  makeInterpretedValue
    structuralDatraType
    NeverForm
    NoInsertion
    emptyInterpretedMap
    (SingletonAtlasMapFederation emptyInterpretedMap)
    NonTotalInterpretedMap
    DefinedInterpretedMapLength
    NeverSemantics

protectInterpretedValue
  :: DynamicScopeLabel
  -> NonEmpty ScopeProtectionPolicy
  -> InterpretedValue
  -> InterpretedValue
protectInterpretedValue label policies value = value
  { interpretedScopeProtection = Just
      (ScopeProtection label (normalizePolicies policies))
  }
  where
    normalizePolicies (first NonEmpty.:| remaining) =
      first NonEmpty.:| foldr add [] remaining
      where
        add policy accumulated
          | policy == first || policy `elem` accumulated = accumulated
          | otherwise = policy : accumulated

withoutScopeProtection :: InterpretedValue -> InterpretedValue
withoutScopeProtection value = value { interpretedScopeProtection = Nothing }

makeSingletonInterpretedValue
  :: DatraType
  -> ValueForm
  -> InsertionCapability
  -> InterpretedMap
  -> InterpretedValueTotality
  -> ValueSemantics
  -> InterpretedValue
makeSingletonInterpretedValue datraType form capability valueMap totality =
  withOrderedAtlasMapView
    . makeInterpretedValue
      datraType
      form
      capability
      valueMap
      (SingletonAtlasMapFederation valueMap)
      totality
      DefinedInterpretedMapLength

-- | Whether an evaluated value denotes the canonical empty map / empty string (@()@ / @""@).
isEmptyMap :: InterpretedValue -> Bool
isEmptyMap value =
  interpretedValueHasTotalMap value
    && interpretedMapPageCardinality (interpretedMap value) == 0
    && interpretedSemanticResult value == CanonicalMap 0 []

makeDependentSumCollectionValue
  :: DependentSumStructure
  -> ValueSemantics
  -> InterpretedValue
  -> (InterpretedValue -> Either InterpretingError InterpretedValue)
  -> InterpretedValue
makeDependentSumCollectionValue structure semantics staticTarget specify =
  makeInterpretedValue
    structuralDatraType
    (DependentSumForm (EvaluatedDependentSum staticTarget specify Nothing Nothing structure))
    (interpretedInsertionCapability staticTarget)
    (interpretedMap staticTarget)
    (interpretedAtlasMapFederation staticTarget)
    NonTotalInterpretedMap
    IndeterminateInterpretedMapLength
    semantics

makeListDependentSumValue
  :: InterpretedValue
  -> InterpretedValue
  -> (InterpretedValue -> Either InterpretingError InterpretedValue)
  -> InterpretedValue
makeListDependentSumValue elementType =
  makeDependentSumCollectionValue
    (ListDependentSum elementType)
    (ListSemantics (interpretedSemantics elementType))

makeStreamDependentSumValue
  :: InterpretedValue
  -> InterpretedValue
  -> (InterpretedValue -> Either InterpretingError InterpretedValue)
  -> InterpretedValue
makeStreamDependentSumValue elementType =
  makeDependentSumCollectionValue
    (StreamDependentSum elementType)
    (StreamSemantics (interpretedSemantics elementType))

-- | Attach an existential dependent-sum capability directly to a function
-- value without wrapping it in a standalone 'DependentSumForm'.
attachExistentialDependentSum
  :: InterpretedValue
  -> (InterpretedValue -> Either InterpretingError InterpretedValue)
  -> InterpretedValue
  -> InterpretedValue
attachExistentialDependentSum staticTarget specify value =
  case interpretedForm value of
    FunctionForm function -> value
      { interpretedStoredForm = FunctionForm function
          { functionDependentSum = Just
              (EvaluatedDependentSum
                staticTarget specify Nothing Nothing ExistentialDependentSum)
          }
      }
    _ -> value

-- | Observe the existential capability of a value independently of its
-- primary runtime form. Ordinary dependent sums carry the capability in their
-- form; generic functions attach the same capability while remaining
-- callable and canonically rendered as functions.
dependentSumView :: InterpretedValue -> Maybe EvaluatedDependentSum
dependentSumView value =
  case interpretedForm value of
    DependentSumForm dependent -> Just dependent
    FunctionForm function -> functionDependentSum function
    _ -> Nothing

-- | Recover the common member type of a homogeneous dependent-sum family.
-- This is deliberately phrased in terms of the semantic dependent-sum
-- capability: callers do not need to know whether the family came from a
-- finite list, an omega stream, or a disjoint union of the two.
dependentSumElementType :: InterpretedValue -> Maybe InterpretedValue
dependentSumElementType value =
  case interpretedSpecificationTargetEvidence value
      >>= dependentSumElementType of
    Just elementType -> Just elementType
    Nothing ->
      case evaluatedDependentSumStructure <$> dependentSumView value of
        Just (ListDependentSum elementType) -> Just elementType
        Just (StreamDependentSum elementType) -> Just elementType
        _ -> case interpretedForm value of
          EitherForm alternatives -> commonElementType
            (dependentSumElementType (evaluatedEitherLeft alternatives))
            (dependentSumElementType (evaluatedEitherRight alternatives))
          SpecificationForm specification ->
            dependentSumElementType (evaluatedSpecificationTarget specification)
          AssignmentForm specification ->
            dependentSumElementType (evaluatedSpecificationTarget specification)
          FederationSpecificationForm _ _ branches ->
            commonElementTypes (map dependentSumElementType branches)
          _ -> Nothing
  where
    commonElementType (Just left) (Just right)
      | valuesProveEqual left right =
          Just left
    commonElementType _ _ = Nothing
    commonElementTypes [] = Nothing
    commonElementTypes (first : remaining) =
      foldl commonElementType first remaining

hasDependentArgumentFamily :: InterpretedValue -> Bool
hasDependentArgumentFamily value =
  case dependentSumView value of
    Just _ -> True
    Nothing -> case interpretedForm value of
      EitherForm alternatives ->
        hasDependentArgumentFamily (evaluatedEitherLeft alternatives)
          || hasDependentArgumentFamily (evaluatedEitherRight alternatives)
      _ -> False

-- | Retain the target established by successful specification without
-- replacing the source's runtime representation. Evaluation paths that need
-- type-directed structure can recover the proof instead of re-validating or
-- guessing it from the erased source value.
withSpecificationTargetEvidence
  :: InterpretedValue
  -> InterpretedValue
  -> InterpretedValue
withSpecificationTargetEvidence target value = value
  { interpretedSpecificationTargetEvidence = Just target }

-- | The semantic, ordinal-indexed view of a genuinely ordered Atlas map.
-- This is separate from 'interpretedMap': every runtime value has an erased
-- map presentation, but not every value denotes an ordered family whose
-- positions may be used as generic witnesses.
orderedAtlasMapView
  :: InterpretedValue
  -> Maybe (OrdinalOrderedValues (Either InterpretingError InterpretedValue))
orderedAtlasMapView = interpretedOrderedAtlasMapView

-- | Expose the value's own final-page ordering as a semantic ordered-map
-- capability.
withOrderedAtlasMapView :: InterpretedValue -> InterpretedValue
withOrderedAtlasMapView value =
  withOrderedAtlasMapValues
    (OrdinalOrderedValues (interpretedMapFinalOrderType valueMap)
      (sequence . interpretedMapValueAtChecked valueMap))
    value
  where
    valueMap = interpretedMap value

-- | Attach an explicitly constructed semantic ordering. Range adapters use
-- this when their erased insertion coordinates differ from their Datra
-- witness values, as for descending integer ranges.
withOrderedAtlasMapValues
  :: OrdinalOrderedValues (Either InterpretingError InterpretedValue)
  -> InterpretedValue
  -> InterpretedValue
withOrderedAtlasMapValues values value =
  value { interpretedOrderedAtlasMapView = Just values }

-- | The single lazy map capability shared by product and sum generics.  The
-- ordinal carrier is authoritative for access and concatenation; foliage is
-- only its fair natural traversal, so it can never drift onto another family.
data CoalizedMapView = CoalizedMapView
  { coalizedMapOrdinalValue :: InterpretedValue
  , coalizedMapFoliageTraversal :: FoliageMap
  }

-- | Retain a value's primary behavior while exposing another value through
-- ordinary Atlas access. Generic functions of either polarity use the same
-- coalized view: direct access keeps the source ordinal indexing, while
-- consumers that enumerate use the attached foliage traversal.
withCoalizedMapView :: InterpretedValue -> InterpretedValue -> InterpretedValue
withCoalizedMapView view =
  attachCoalizedMapView (CoalizedMapView
    view
    (foliageMap (interpretedMapFinalOrderType (interpretedMap view))))

attachCoalizedMapView :: CoalizedMapView -> InterpretedValue -> InterpretedValue
attachCoalizedMapView projection value = value
  { interpretedInsertionCapability = interpretedInsertionCapability view
  , interpretedMap = interpretedMap view
  , interpretedAtlasMapFederation = interpretedAtlasMapFederation view
  , interpretedTotalAtlasMap = interpretedTotalAtlasMap view
  , interpretedOrderedAtlasMapView = orderedAtlasMapView view
  , interpretedDependentDeclarationFamily = interpretedDependentDeclarationFamily view
  , interpretedCoalizedMapView = Just projection
  }
  where
    view = coalizedMapOrdinalValue projection

-- | Attach the exact access map of a dependent family.  The structural
-- target remains available for ordinary static reasoning, while projection
-- is delayed until a concrete insertion is supplied.
withDependentSumAccess
  :: (InterpretedValue -> Either InterpretingError InterpretedValue)
  -> InterpretedValue
  -> InterpretedValue
withDependentSumAccess access value =
  mapDependentSumView
    (\dependent -> dependent { evaluatedDependentSumAccess = Just access })
    value

-- | Retain a structural target that contains every identifier admitted by
-- the dependent family.  Nested projections use this for the named argument
-- pass before selecting one concrete fibre.
withDependentSumReservationTarget
  :: InterpretedValue
  -> InterpretedValue
  -> InterpretedValue
withDependentSumReservationTarget target value =
  mapDependentSumView
    (\dependent -> dependent
      { evaluatedDependentSumReservationTarget = Just target })
    value

mapDependentSumView
  :: (EvaluatedDependentSum -> EvaluatedDependentSum)
  -> InterpretedValue
  -> InterpretedValue
mapDependentSumView operation value =
  case interpretedForm value of
    DependentSumForm dependent -> value
      { interpretedStoredForm = DependentSumForm (operation dependent) }
    FunctionForm function -> value
      { interpretedStoredForm = FunctionForm function
          { functionDependentSum = operation <$> functionDependentSum function }
      }
    _ -> value

-- | A lazily indexed Atlas map.  This is the erased runtime presentation of
-- a dependent family's page projection; values are demanded through normal
-- Atlas access rather than materialized eagerly.
makeLazyMapValue
  :: Ordinal
  -> (Ordinal -> Maybe InterpretedValue)
  -> InterpretedValue
makeLazyMapValue orderType valueAt =
  makeCheckedLazyMapValue orderType (Right . valueAt)

-- | A lazily indexed Atlas map whose demanded members may fail evaluation.
-- The ordinary ordered view remains available for structural operations, but
-- checked access preserves a binding failure instead of confusing it with an
-- unavailable ordinal.
makeCheckedLazyMapValue
  :: Ordinal
  -> (Ordinal -> Either InterpretingError (Maybe InterpretedValue))
  -> InterpretedValue
makeCheckedLazyMapValue orderType produce =
  withOrderedAtlasMapView
    (makeInterpretedValue
      structuralDatraType
      MapForm
      NoInsertion
      valueMap
      (SingletonAtlasMapFederation valueMap)
      NonTotalInterpretedMap
      DefinedInterpretedMapLength
      (MapSemantics 1 []))
  where
    values = OrdinalOrderedValues orderType
      (either (const Nothing) id . valueAt)
    valueAt position
      | position `ordinalLT` orderType = produce position
      | otherwise = Right Nothing
    valueMap = InterpretedMap
        1
        values
        valueAt
        []

interpretedValueHasTotalMap :: InterpretedValue -> Bool
interpretedValueHasTotalMap = maybe False (const True) . interpretedTotalAtlasMap

interpretedTypeIsTotal :: InterpretedValue -> Bool
interpretedTypeIsTotal value =
  interpretedValueHasTotalMap value
    || case datraTypeFamily
        (interpretedDatraType value) of
      ExpressionBlockTypeFamily -> True
      DeclarationExpressionTypeFamily -> case interpretedForm value of
        DeclarationExpressionForm _ -> True
        _ -> False
      FunctionTypeFamily -> case interpretedFunction value of
        Just function -> maybe False (const True) (functionSource function)
        Nothing -> False
      _ -> False

interpretedCanonicalResult :: InterpretedValue -> CanonicalResult
interpretedCanonicalResult value =
  case coalizedMapResult value of
    Just result -> result
    Nothing -> canonicalResult (interpretedSemantics value)

-- | Canonical rendering is a consumer of a coalized map, not part of its
-- construction. It follows the same foliage traversal for every ordinal
-- order: finite foliage terminates, while transfinite foliage stays lazy and
-- productive. Functions retain their callable presentation until
-- concatenation produces a map value.
coalizedMapResult :: InterpretedValue -> Maybe CanonicalResult
coalizedMapResult value = do
  guard (case interpretedDependentDeclarationApplication value of
    Nothing -> True
    Just _ -> False)
  guard (case interpretedForm value of
    FunctionForm _ -> False
    _ -> True)
  coalized <- interpretedCoalizedMapView value
  let valueMap = interpretedMap (coalizedMapOrdinalValue coalized)
  pure (CanonicalMap
    (interpretedMapPageCardinality valueMap)
    (componentsAt coalized valueMap 0))

componentsAt
  :: CoalizedMapView
  -> InterpretedMap
  -> Natural
  -> [CanonicalResult]
componentsAt coalized valueMap rank =
  case foliageMapPositionAt
      (coalizedMapFoliageTraversal coalized) rank of
    Nothing -> []
    Just position ->
      case interpretedMapValueAt valueMap position of
        Nothing -> componentsAt coalized valueMap (rank + 1)
        Just member -> interpretedCanonicalResult member
          : componentsAt coalized valueMap (rank + 1)

-- | Structural identity for type checks and semantic comparisons.
interpretedSemanticResult :: InterpretedValue -> CanonicalResult
interpretedSemanticResult = canonicalResult . interpretedSemantics

withInterpretedSemantics
  :: ValueSemantics
  -> InterpretedValue
  -> InterpretedValue
withInterpretedSemantics semantics value = value
  { interpretedSemantics = semantics }

withIntegerRangeDescription
  :: IntegerRangeDescription
  -> InterpretedValue
  -> InterpretedValue
withIntegerRangeDescription description value = value
  { interpretedIntegerRangeDescription = Just description }

withFunctionInverse
  :: Either InterpretingError FunctionInverseProof
  -> InterpretedValue
  -> InterpretedValue
withFunctionInverse inverse value = value
  { interpretedFunctionInverse = Just inverse }

-- | Attach the complete canonical-value witness produced by a non-@rule@
-- declaration without forcing presentation formatting or altering semantic
-- equality, specification, or subfederation.
withCanonicalValueWitness
  :: DeclarationCanonicalWitness
  -> InterpretedValue
  -> InterpretedValue
withCanonicalValueWitness witness value = value
  { interpretedCanonicalValueWitness = Just witness
  }

interpretedValueKind :: InterpretedValue -> InterpretedValueKind
interpretedValueKind value
  | Just _ <- interpretedDependentDeclarationApplication value =
      FunctionValueKind
  | otherwise = case interpretedForm value of
    NeverForm -> MapValueKind
    PrimitiveTypeForm (SyntaxPrimitive _) -> FunctionValueKind
    PrimitiveTypeForm _ -> RangeValueKind
    FunctionForm _ -> FunctionValueKind
    ExpressionBlockForm _ -> ExpressionBlockValueKind
    ExpressionBlockTypeForm -> ExpressionBlockValueKind
    DeclarationExpressionForm _ -> DeclarationExpressionValueKind
    DeclarationExpressionTypeForm -> DeclarationExpressionValueKind
    ExplicitForm (EvaluatedExplicit _ NaturalOrigin _) -> NaturalValueKind
    ExplicitForm _ -> ExplicitOrdinalValueKind
    IntegerForm _ -> IntegerValueKind
    IntegerLimitForm _ -> IntegerValueKind
    BooleanForm _ -> BooleanValueKind
    NothingForm -> MapValueKind
    FormulationForm _ -> FormulationValueKind
    RangeForm _ -> RangeValueKind
    NaturalRangeForm _ -> RangeValueKind
    ValuedNaturalRangeForm _ -> RangeValueKind
    IntegerRangeForm _ -> RangeValueKind
    ValuedIntegerRangeForm _ -> RangeValueKind
    EitherForm _ -> EitherValueKind
    ArgumentativeMapForm _ _ -> MapValueKind
    SkipForm _ -> FormulationValueKind
    FederationSpecificationForm _ _ _ -> SpecificationValueKind
    RangeConcatenationForm _ _ -> RangeConcatenationValueKind
    NonEmptyStringForm _ -> AsciiStringValueKind
    StringFederationForm _ -> MapValueKind
    StringTemplateForm _ -> AsciiStringValueKind
    IdentifierExpressionForm _ -> IdentifierExpressionValueKind
    IdentifierFederationForm _ -> IdentifierExpressionValueKind
    SpecificationForm _ -> SpecificationValueKind
    AssignmentForm _ -> SpecificationValueKind
    DependentArgumentTypeForm _ -> DependentArgumentTypeValueKind
    DependentSumForm _ -> MapValueKind
    CoalizationForm _ -> MapValueKind
    SequentialMapForm -> MapValueKind
    ExpansionMapForm _ _ -> MapValueKind
    ConcatenatedMapForm _ _ -> MapValueKind
    MapForm -> MapValueKind

interpretedExplicitOrdinal
  :: InterpretedValue
  -> Maybe (Natural, Ordinal)
interpretedExplicitOrdinal value =
  case interpretedForm value of
    ExplicitForm explicitValue -> Just (explicitOrdinal explicitValue)
    _ -> Nothing

interpretedSpecificationSourceValue
  :: InterpretedValue
  -> Maybe InterpretedValue
interpretedSpecificationSourceValue value =
  case interpretedForm value of
    SpecificationForm specification ->
      Just (evaluatedSpecificationSourceValue specification)
    _ -> Nothing

interpretedSpecificationValues
  :: InterpretedValue
  -> Maybe (InterpretedValue, InterpretedValue)
interpretedSpecificationValues value =
  case interpretedForm value of
    SpecificationForm specification -> Just
      ( evaluatedSpecificationSourceValue specification
      , evaluatedSpecificationTarget specification
      )
    _ -> Nothing

interpretedAssignmentValues
  :: InterpretedValue
  -> Maybe (InterpretedValue, InterpretedValue)
interpretedAssignmentValues value =
  case interpretedForm value of
    AssignmentForm specification -> Just
      ( evaluatedSpecificationSourceValue specification
      , evaluatedSpecificationTarget specification
      )
    _ -> Nothing

interpretedFederationSpecificationBranches
  :: InterpretedValue
  -> Maybe [InterpretedValue]
interpretedFederationSpecificationBranches value =
  case interpretedForm value of
    FederationSpecificationForm _ _ branches -> Just branches
    _ -> Nothing

interpretedFederationSpecificationSourceValue
  :: InterpretedValue
  -> Maybe InterpretedValue
interpretedFederationSpecificationSourceValue value =
  case interpretedForm value of
    FederationSpecificationForm source _ _ -> Just source
    _ -> Nothing

interpretedInteger :: InterpretedValue -> Maybe Integer
interpretedInteger value =
  case interpretedForm value of
    IntegerForm integer -> Just integer
    IntegerLimitForm (FiniteInteger integer) -> Just integer
    ExplicitForm (EvaluatedExplicit 1 _ explicitValue) ->
      toInteger <$> naturalAtOrdinal (superEllipsisValueOrdinal explicitValue)
    _ -> Nothing

interpretedFormulationLevel :: InterpretedValue -> Maybe Natural
interpretedFormulationLevel value =
  case interpretedForm value of
    FormulationForm formulation ->
      Just (someSuperEllipsisLevel formulation)
    _ -> Nothing

interpretedRangeDescription
  :: InterpretedValue
  -> Maybe Range.SuperEllipsisRangeDescription
interpretedRangeDescription value =
  case interpretedForm value of
    RangeForm valueRange -> Just (rangeDescription valueRange)
    NaturalRangeForm valueRange ->
      Just (rangeDescription (naturalRangeAsEvaluatedRange valueRange))
    ValuedNaturalRangeForm valueRange ->
      Just (rangeDescription (valuedNaturalRangeAsEvaluatedRange valueRange))
    _ -> Nothing

interpretedMapFinalOrderType :: InterpretedMap -> Ordinal
interpretedMapFinalOrderType =
  ordinalOrderedValuesOrderType . interpretedMapFinalValues

interpretedMapValueAt
  :: InterpretedMap
  -> Ordinal
  -> Maybe InterpretedValue
interpretedMapValueAt = ordinalOrderedValueAt . interpretedMapFinalValues

interpretedMapValueAtChecked
  :: InterpretedMap
  -> Ordinal
  -> Either InterpretingError (Maybe InterpretedValue)
interpretedMapValueAtChecked = interpretedMapCheckedValueAt

explicitOrdinal :: EvaluatedExplicit -> (Natural, Ordinal)
explicitOrdinal (EvaluatedExplicit level _ value) =
  (level, superEllipsisValueOrdinal value)

explicitInsertion :: EvaluatedExplicit -> SomeSuperEllipsisInsertion
explicitInsertion (EvaluatedExplicit _ _ value) =
  eraseSuperEllipsisInsertion (superEllipsisValueInsertion value)

rangeDescription
  :: EvaluatedRange
  -> Range.SuperEllipsisRangeDescription
rangeDescription (EvaluatedRange _ _ valueRange) =
  Range.describeSuperEllipsisRange valueRange

evaluatedRangeLevel :: EvaluatedRange -> Natural
evaluatedRangeLevel (EvaluatedRange level _ _) = level

evaluatedRangeAccessPolicy :: EvaluatedRange -> RangeAccessPolicy
evaluatedRangeAccessPolicy (EvaluatedRange _ policy _) = policy

rangeInsertion :: EvaluatedRange -> SomeSuperEllipsisInsertion
rangeInsertion (EvaluatedRange _ _ valueRange) =
  eraseSuperEllipsisInsertion
    (Range.superEllipsisRangeInsertion valueRange)

naturalRangeAsEvaluatedRange :: EvaluatedNaturalRange -> EvaluatedRange
naturalRangeAsEvaluatedRange (EvaluatedNaturalRange valueRange) =
  EvaluatedRange
    1
    ClippableRangeFederation
    (NaturalRange.naturalRangeEllipsisRange valueRange)

valuedNaturalRangeAsEvaluatedRange
  :: EvaluatedValuedNaturalRange
  -> EvaluatedRange
valuedNaturalRangeAsEvaluatedRange
    (EvaluatedValuedNaturalRange valueRange) =
  EvaluatedRange
    1
    ExactRangeInsertion
    (ValuedNaturalRange.valuedNaturalRangeEllipsisRange valueRange)

valueRanges :: InterpretedValue -> Maybe [EvaluatedRange]
valueRanges value =
  case interpretedForm value of
    RangeForm valueRange -> Just [valueRange]
    NaturalRangeForm valueRange ->
      Just [naturalRangeAsEvaluatedRange valueRange]
    ValuedNaturalRangeForm valueRange ->
      Just [valuedNaturalRangeAsEvaluatedRange valueRange]
    RangeConcatenationForm ranges _ -> Just ranges
    _ -> Nothing

emptyInterpretedMap :: InterpretedMap
emptyInterpretedMap = InterpretedMap
  0
  emptyOrdinalOrderedValues
  (const (Right Nothing))
  []

singletonMap :: ValueSemantics -> InterpretedValue -> InterpretedMap
singletonMap semantics value =
  InterpretedMap
    1
    (singletonOrdinalOrderedValues value)
    (Right . ordinalOrderedValueAt (singletonOrdinalOrderedValues value))
    [semantics]
