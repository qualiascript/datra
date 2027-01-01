{-# LANGUAGE DeriveTraversable #-}
{-# LANGUAGE GADTs #-}

-- | Mutually recursive runtime value data types and foundational value-core
-- operations shared across the @Evaluation.Value.*@ domain submodules.
module Evaluation.Value.Types
  ( -- * Range & explicit value types
    ExplicitOrigin (..)
  , EvaluatedExplicit (..)
  , RangeAccessPolicy (..)
  , EvaluatedRange (..)
  , EvaluatedNaturalRange (..)
  , EvaluatedValuedNaturalRange (..)
  , EvaluatedIntegerRange (..)
  , EvaluatedValuedIntegerRange (..)
  , EvaluatedEither (..)
    -- * Standalone declaration values
  , DeclarationRule (..)
  , DeclarationHeadRule
  , DeclarationBodyRule
  , DeclarationAssignment (..)
  , EvaluatedDependentDeclarationValue (..)
  , declarationBodyValue
  , declarationAssignedValue
  , declarationEffectivePayload
  , declarationHeadRequirement
  , declarationIsOptional
  , DeclarationMemberKind (..)
    -- * Dependent sums & existential views
  , CollectionDependentSumKind (..)
  , CollectionDependentSum (..)
  , ExistentialPackageView (..)
  , DependentSumView (..)
    -- * Atlas maps & specifications
  , InterpretedTotalAtlasMap (..)
  , EvaluatedAtlasMapFederationMember (..)
  , EvaluatedSpecification (..)
    -- * Slot matching & functions
  , SlotReplacement (..)
  , MatchedSlotBinding (..)
  , MatchedArgumentBindings
  , makeMatchedArgumentBindings
  , matchedGenericBindings
  , matchedSlotBindings
  , matchedNamedBindings
  , matchedSlotValues
  , PreparedFunctionArgument (..)
  , EvaluatedFunctionInvocation (..)
  , FunctionInvoker
  , CodomainValidation (..)
  , FunctionSignatureAttachment (..)
  , FunctionKind (..)
  , EvaluatedFunction (..)
    -- * Expression blocks
  , EvaluatedExpressionBlockClosure (..)
  , BlockScopes (..)
  , EvaluatedExpressionBlockOrigin (..)
  , EvaluatedExpressionBlock (..)
    -- * Core value forms & carriers
  , CapturedSyntaxExpression (..)
  , SymbolicTerm
  , ValueForm (..)
  , ValueSpecification (..)
  , valueSpecificationTarget
  , valueSpecificationSourceValue
  , ValueView (..)
  , InsertionCapability (..)
  , InterpretedMap (..)
  , NamedMember (..)
    -- * Prepared declarations & canonical evidence
  , PreparedDependentSlot (..)
  , PreparedDependentDeclaration (..)
  , DeclarationSourceWitness (..)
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
  , PreparedBranchCache (..)
  , DeclarationNameEvidence (..)
  , EvaluatedDependentDeclarationImplementation (..)
  , EvaluatedDependentDeclarationBranch (..)
    -- * Scopes, layers & namespaces
  , ScopeActivation (..)
  , ConstantSlotTag
  , ConstantId
  , OrderPoint (..)
  , ScopeConstraints (..)
  , emptyScopeConstraints
  , scopeConstraintsAreEmpty
  , DeclarationEvidencePolicy
  , noDeclarationEvidence
  , makeDeclarationEvidencePolicy
  , applyDeclarationEvidencePolicy
  , Scope (..)
  , ContextualTarget (..)
  , ContextualChain
  , DependentDeclarationBinding (..)
  , ScopedDependentDeclaration (..)
  , ScopedDependentDeclarationBranch (..)
  , DeclarationLayerImportPolicy (..)
  , DependentDeclarationLayerContent (..)
  , DependentDeclarationLayer (..)
  , OpenedDeclarationProvider (..)
  , GroupAdmissionStatus (..)
  , DeclarationGroupIndex (..)
  , DeclarationGroup (..)
  , ScopeProtection (..)
  , LazyMember (..)
  , NamedNamespace (..)
  , OrdinalMemberProjection
  , OrdinalAvailability (..)
  , DeclarationFamilyEnumeration (..)
  , DependentDeclarationFamily (..)
    -- * Federations, carriers, annotations & InterpretedValue
  , InterpretedAtlasMapFederationPrimitive (..)
  , InterpretedAtlasMapFederation
  , ValueCarrier (..)
  , CoalizedMapView (..)
  , CoalizedViewState (..)
  , ValueAnnotations (..)
  , emptyValueAnnotations
  , InterpretedValue (..)
  , Lengthable (..)
  , InterpretedValueLength (..)
  , OrderedViewSpec (..)
    -- * Foundational value constructors & observations
  , valuesProveEqual
  , decideValueEquality
  , evaluatedInputSemantics
  , buildValue
  , modifyAnnotations
  , updateValueForm
  , interpretedSpecification
  , interpretedCanonicalValueWitness
  , interpretedScopeProtection
  , interpretedSpecificationTargetEvidence
  , interpretedIntegerRangeDescription
  , externalCoalizedOrdinalValue
  , effectiveCarrier
  , interpretedInsertionCapability
  , interpretedMap
  , interpretedAtlasMapFederation
  , interpretedTotalAtlasMap
  , interpretedValueHasTotalMap
  , isEmptyMap
  , interpretedTypeFamily
  , interpretedValueKind
  , formAllowsTotalMap
  , decideClosedPublicResultContract
  , lazyOrderContract
  , formPublicContract
  , specificationPublicContract
  , valueView
  , exactValueForm
  , valueSourceForm
  , valueFederation
  , valueFederationForm
  , makeOpaqueSingletonValue
  , makeOpenTypeValue
  , makeOpaqueFederationValue
  , makeTotalAtlasMapValue
  , makeTotalMapValue
  , makeFederationMapValue
  , neverValue
  , isNeverValue
  , federationHasAtomicInhabitants
  , makeInhabitantValue
  , makeOccurrenceInhabitant
  , interpretedInhabitant
  , inhabitantBound
  , symbolicTermOf
  , symbolicTermFreeOccurrences
  , valueFreeOccurrences
  , valueContainsOpenInhabitant
  , primitiveTypeValue
  , anyTypeValue
  , ordinalTypeValue
  , rangeTypeValue
  , valuedRangeTypeValue
  , rangePrimitiveTypeValue
  , syntaxCategoryTypeValue
  , emptyInterpretedMap
  , singletonMap
  , interpretedMapFinalOrderType
  , interpretedMapValueAt
  , interpretedMapValueAtChecked
  , mapOrderedSequence
  , resolveOrderedView
  ) where

import AtlasMapFederationExpression
  ( AtlasMapFederationExpression (SingletonAtlasMapFederation)
  )
import BooleanType (DatraBoolean)
import Data.List.NonEmpty (NonEmpty)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (isJust)
import Data.Set (Set)
import Data.Set qualified as Set
import DatraLanguage.AST
  ( BranchIndex
  , DeclarationModifier
  , DependentDeclaration
  , Expression
  , ProviderDepth
  )
import DatraLanguage.ContextualRole (ContextualRole)
import DatraLanguage.DependentDeclaration
  ( BlockDeclarationModifiers
  , BlockEntry
  , DependentDeclarationBranch
  , blockModifiersToList
  )
import DatraLanguage.SlotIndex
  ( PriorityKeyIndex
  , SlotIndex
  , SlotMap
  , emptySlotMap
  , nullSlotMap
  , zeroSlot
  )
import DatraOrdinal (Ordinal, naturalAtOrdinal)
import DatraTypes.EvaluationIdentity (EvaluationIdentity)
import DatraTypes.ExpressionBlock (ExpressionBlock)
import DatraTypes.FunctionType (GenericBinderIndex)
import DatraTypes.NativeDeclarationHook (NativeDeclarationHook)
import DatraTypes.Strings.Internal.Lang (NonEmptyStringLang, StringLang)
import DatraTypes.Strings.Internal.Template
  ( CompiledStringTemplate
  , CompiledTemplateResult
  )
import DatraTypes.Strings.Internal.Text (NonEmptyDatraString)
import Evaluation.Constraints.Implication
  ( AtomId
  , AtomSlotTag
  , ImplicationStore
  , emptyImplicationStore
  , implicationStoreIsEmpty
  )
import Evaluation.Constraints.Order
  ( OrderGraph
  , emptyOrderGraph
  , orderGraphIsEmpty
  )
import Evaluation.DatraType
import Evaluation.Error
  ( CallPreparationFailure
  , InterpretedValueKind (..)
  , InterpretingError
  )
import Evaluation.Inhabitation (FederationInhabitation (..), uniqueInhabitantFrom)
import Evaluation.Slot
import Evaluation.Specification.Decision (Decision (..))
import Evaluation.Value.Semantics
import IntegerRange qualified
import NaturalRange qualified
import Numeric.Natural (Natural)
import NumericalOperators.NumericalOperand (SomeSuperEllipsis)
import OrdinalEnumeration (OrdinalEnumeration)
import OrdinalSequence
  ( OrdinalSequence (..)
  , emptyOrdinalSequence
  , singletonOrdinalSequence
  )
import StringInterpolation (DeclarativeCapture)
import StringInterpolation.Matching (MatcherIndex)
import SuperEllipsisInsertion (SomeSuperEllipsisInsertion)
import SuperEllipsisRange qualified as Range
import SuperEllipsisValue (SuperEllipsisValue)
import ValuedIntegerRange qualified
import ValuedNaturalRange qualified

data ExplicitOrigin = NaturalOrigin | ComputedOrigin

data EvaluatedExplicit where
  EvaluatedExplicit
    :: FormulationLevel
    -> ExplicitOrigin
    -> SuperEllipsisValue target scope
    -> EvaluatedExplicit

-- | The behavior retained by a range when it is later used as an access
-- selector. Range values share a normalized insertion representation, but
-- their surface families deliberately do not share access semantics.
data RangeAccessPolicy
  = ClippableConcreteRange
  | ClippableRangeFederation
  | ExactRangeInsertion
  deriving (Eq)

data EvaluatedRange where
  EvaluatedRange
    :: FormulationLevel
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

-- | Unified rule for a standalone declaration's head or body.
-- 'ruleDependence' is 'Nothing' whenever the rule is constant (either it does
-- not reference @it@, or its counterpart is a total value). When open and
-- @it@-dependent over a non-total counterpart, 'ruleDependence' holds an
-- 'EvaluatedExpressionBlock' value (reusing 'ExpressionBlockSemantics' /
-- 'UnresolvedExpressionBlockSemantics') and 'ruleInstantiate' evaluates at a
-- supplied counterpart witness.
data DeclarationRule val arg res = DeclarationRule
  { ruleValue       :: !val
  , ruleDependence  :: !(Maybe InterpretedValue)
  , ruleInstantiate :: !(arg -> Either InterpretingError res)
  }

type DeclarationHeadRule =
  DeclarationRule (Maybe NamedSlotBinding) InterpretedValue (Maybe NamedSlotBinding)

type DeclarationBodyRule =
  DeclarationRule InterpretedValue InterpretedValue InterpretedValue

-- | Validated assignment payload retained on @a : T := v@ / @a? : T := v@.
data DeclarationAssignment = DeclarationAssignment
  { assignedRawValue :: !InterpretedValue
  , assignedSpecifiedValue :: !InterpretedValue
  }

-- | Dedicated opaque runtime value for all standalone dependent declarations
-- (@a : T@, @a? : T@, @a := v@, @a? := v@, @a : T := v@, @a? : T := v@).
data EvaluatedDependentDeclarationValue = EvaluatedDependentDeclarationValue
  { evaluatedDeclHead :: !DeclarationHeadRule
  , evaluatedDeclBody :: !DeclarationBodyRule
  , evaluatedDeclAssignment :: !(Maybe DeclarationAssignment)
  , evaluatedDeclNameValue :: !InterpretedValue
  }

declarationBodyValue :: EvaluatedDependentDeclarationValue -> InterpretedValue
declarationBodyValue = ruleValue . evaluatedDeclBody

declarationAssignedValue :: EvaluatedDependentDeclarationValue -> Maybe InterpretedValue
declarationAssignedValue = fmap assignedRawValue . evaluatedDeclAssignment

declarationEffectivePayload :: EvaluatedDependentDeclarationValue -> InterpretedValue
declarationEffectivePayload decl =
  maybe (declarationBodyValue decl) id (declarationAssignedValue decl)

declarationHeadRequirement :: EvaluatedDependentDeclarationValue -> SlotNameRequirement
declarationHeadRequirement decl =
  maybe RequiredSlotName namedSlotRequirement (ruleValue (evaluatedDeclHead decl))

declarationIsOptional :: EvaluatedDependentDeclarationValue -> Bool
declarationIsOptional decl = case declarationHeadRequirement decl of
  OptionalSlotName -> True
  RequiredSlotName -> False

-- | Whether a declaration specification matched a fixed single-literal target
-- (delegating projections to the underlying member) or selected one name from
-- a multi-name / @it@-dependent head (projecting @[selectedName, underlying]@).
data DeclarationMemberKind
  = FixedNameDeclarationMember
  | SelectedNameDeclarationMember

valuesProveEqual :: InterpretedValue -> InterpretedValue -> Bool
valuesProveEqual left right =
  semanticsProveEqual (interpretedSemantics left) (interpretedSemantics right)

-- | Decide semantic equality between two evaluated values.
decideValueEquality :: InterpretedValue -> InterpretedValue -> Decision ()
decideValueEquality left right =
  decideSemanticEquality (interpretedSemantics left) (interpretedSemantics right)

-- | Structural provenance that remains meaningful after a source-level
-- declaration has been evaluated. This records constructors recognized by
-- their ordinary expression shape; it does not retain or inspect a binding
-- name from the standard library.
data CollectionDependentSumKind
  = ListDependentSum InterpretedValue
  | StreamDependentSum InterpretedValue

-- | A recursive collection dependent sum (@List@ / @Stream@) carrying its
-- static @omega@-indexed target, membership validator, and total element-access
-- projection.
data CollectionDependentSum = CollectionDependentSum
  { collectionStaticTarget :: InterpretedValue
  , collectionSpecify
      :: InterpretedValue -> Either InterpretingError InterpretedValue
  , collectionAccess
      :: InterpretedValue -> Either InterpretingError InterpretedValue
  , collectionKind :: CollectionDependentSumKind
  }

-- | Existential package validation view owned strictly by existential
-- 'CallableFunction's. 'existentialReservationTarget' stays a lazy thunk so
-- creating a generic function never eagerly executes its body.
data ExistentialPackageView = ExistentialPackageView
  { existentialStaticTarget :: InterpretedValue
  , existentialSpecify
      :: InterpretedValue -> Either InterpretingError InterpretedValue
  , existentialReservationTarget :: Maybe InterpretedValue
  }

-- | Total sum over collection and existential dependent-sum views for shared
-- specification and subfederation consumers.
data DependentSumView
  = CollectionSumView CollectionDependentSum
  | ExistentialSumView ExistentialPackageView

-- | Runtime erasure of the proof-bearing 'TotalAtlasMap'. This certificate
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
  | EvaluatedDependentDeclarationMember
      !DeclarationMemberKind
      EvaluatedAtlasMapFederationMember
  | EvaluatedDependentSumMember InterpretedValue
  | EvaluatedCanonicalTypeMember ValueSemantics
  | EvaluatedSingletonAtlasMapMember ValueSemantics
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

-- | Explicitly distinguishes a supplied argument/replacement value from an
-- explicit positional skip (@*@), avoiding nested @Maybe@ encodings.
data SlotReplacement
  = SuppliedSlot !InterpretedValue
  | SkippedSlot

-- | One matched ordinary parameter or capture slot (named or unnamed). Its
-- 'ParameterSlotIndex' is owned strictly by the enclosing 'Map' key.
data MatchedSlotBinding = MatchedSlotBinding
  { matchedSlotName :: !(Maybe BinderName)
  , matchedSlotValue :: !InterpretedValue
  }

-- | Opaque map-backed generic and ordinary slot bindings produced by argument
-- preparation. Duplicate bindings per index are unrepresentable by construction.
data MatchedArgumentBindings = MatchedArgumentBindings
  { matchedGenericBindings :: Map GenericBinderIndex InterpretedValue
  , matchedSlotBindings :: Map ParameterSlotIndex MatchedSlotBinding
  }

instance Semigroup MatchedArgumentBindings where
  MatchedArgumentBindings g1 s1 <> MatchedArgumentBindings g2 s2 =
    MatchedArgumentBindings (Map.union g1 g2) (Map.union s1 s2)

instance Monoid MatchedArgumentBindings where
  mempty = MatchedArgumentBindings Map.empty Map.empty

makeMatchedArgumentBindings
  :: Map GenericBinderIndex InterpretedValue
  -> Map ParameterSlotIndex MatchedSlotBinding
  -> MatchedArgumentBindings
makeMatchedArgumentBindings = MatchedArgumentBindings

matchedNamedBindings :: MatchedArgumentBindings -> [(BinderName, InterpretedValue)]
matchedNamedBindings bindings =
  [ (name, matchedSlotValue slot)
  | slot <- Map.elems (matchedSlotBindings bindings)
  , Just name <- [matchedSlotName slot]
  ]

matchedSlotValues :: MatchedArgumentBindings -> [InterpretedValue]
matchedSlotValues = map matchedSlotValue . Map.elems . matchedSlotBindings

data PreparedFunctionArgument = PreparedFunctionArgument
  { functionSuppliedArgument :: InterpretedValue
  , functionPreparedArgument :: InterpretedValue
  , functionPreparedBindings :: MatchedArgumentBindings
  }

-- | The value produced by one invocation and the checked semantic contract
-- which governed that result. Generic functions may evaluate their codomain
-- per call, so this cannot in general be recovered from the function's static
-- summary after invocation has completed.
data EvaluatedFunctionInvocation = EvaluatedFunctionInvocation
  { functionInvocationValue :: InterpretedValue
  , functionInvocationContract :: Maybe InterpretedValue
  }

type FunctionInvoker =
  EvaluationIdentity
  -> ScopeActivation
  -> PreparedFunctionArgument
  -> Either InterpretingError EvaluatedFunctionInvocation

-- | Whether a callable's invoker enforces its own dynamic codomain contract or
-- relies on 'applyFunction' to specify the result against static 'functionCodomain'.
data CodomainValidation
  = InvokerValidatesCodomain
  | EnforceStaticCodomain
  deriving (Eq, Show)

-- | Unified body-attachment capability carried by an evaluated function
-- signature so both block bodies and primitive host bodies go through the same
-- dependent-signature authority (whether applied directly or via a binding).
data FunctionSignatureAttachment = FunctionSignatureAttachment
  { signatureAttachBlock
      :: EvaluatedExpressionBlock -> Either InterpretingError InterpretedValue
  , signatureAttachPrimitive
      :: InterpretedValue -> Either InterpretingError InterpretedValue
  }

-- | Sum over function roles so impossible combinations (a function type with
-- closed-block inputs, existential views, or an invoker; a primitive body with
-- syntax or existential views; or a callable with an attachment) are
-- unrepresentable at the type level.
data FunctionKind
  = FunctionSignature
      Expression
      (InterpretedValue -> Either CallPreparationFailure PreparedFunctionArgument)
      (Maybe FunctionSignatureAttachment)
  | DeclarationTemplateCallable
      (Maybe (CompiledTemplateResult InterpretedValue))
      (Maybe (InterpretedValue -> Either CallPreparationFailure PreparedFunctionArgument))
      (Maybe Expression)
      FunctionInvoker
      (Maybe (Either InterpretingError FunctionInverseProof))
  | CallableFunction
      (Maybe (CompiledTemplateResult InterpretedValue))
      (Maybe (InterpretedValue -> Either CallPreparationFailure PreparedFunctionArgument))
      FunctionBodyIdentity
      [ScopedDependentDeclaration]
      FunctionInvoker
      !CodomainValidation
      (Maybe ExistentialPackageView)
      (Maybe (Either InterpretingError FunctionInverseProof))
  | PrimitiveFunctionBody
      FunctionBodyIdentity
      FunctionInvoker
      (Maybe (Either InterpretingError FunctionInverseProof))

data EvaluatedFunction = EvaluatedFunction
  { functionDomain :: InterpretedValue
  , functionCodomain :: InterpretedValue
  , functionKind :: FunctionKind
  }

-- | The structural block closed over its lexical dependencies for canonical
-- equality, presentation, and scope-independent execution.
data EvaluatedExpressionBlockClosure = EvaluatedExpressionBlockClosure
  { blockClosureSource :: ExpressionBlock
  , blockClosureInputs :: [ScopedDependentDeclaration]
  , blockClosureProviders :: [OpenedDeclarationProvider]
  }

-- | Whether a block's declarations and result expression share one lexical
-- home or come from distinct scopes (e.g. a syntax macro combining module
-- declarations with a caller's result expression).
data BlockScopes scope
  = SharedBlockScope !scope
  | SplitBlockScopes !scope !scope
  deriving (Eq, Show, Functor, Foldable, Traversable)

-- | Live lexical origin of a @do ... yield ...@ block. Retained so that
-- execution and function-body attachment preserve exact declaration
-- occurrences, nested scope layers, and lazy capture-schema evaluation without
-- eagerly forcing structural closure collection.
data EvaluatedExpressionBlockOrigin = EvaluatedExpressionBlockOrigin
  { blockOriginScopes :: !(BlockScopes Scope)
  , blockOriginDeclarations :: [BlockEntry Expression]
  , blockOriginResult :: Expression
  }

-- | Opaque sum representation of an expression block: either a live block
-- retaining its defining scopes (plus an optional lazy structural closure for
-- equality) or a detached closed block for replay across serialization.
-- An unbacked block with neither origin nor closure is unrepresentable.
data EvaluatedExpressionBlock
  = LiveExpressionBlock
      !EvaluatedExpressionBlockOrigin
      (Maybe EvaluatedExpressionBlockClosure)
  | ClosedExpressionBlock !EvaluatedExpressionBlockClosure

-- | Unevaluated syntax expression paired with its lexical origin scope,
-- inhabiting @Datra.Expr@ for lazy syntax rules. Constructors are kept private
-- outside 'Evaluation.Value.*'.
data CapturedSyntaxExpression = CapturedSyntaxExpression
  { capturedSyntaxOrigin :: !Scope
  , capturedSyntaxExpression :: !Expression
  }

type SymbolicTerm = SymbolicTermF InterpretedValue

data ValueForm
  = NeverForm
  | PrimitiveTypeForm PrimitiveType
  | FunctionForm EvaluatedFunction
  | DeclarationBranchForm ![PreparedDependentSlot] !NativeDeclarationHook
  | InhabitantForm !InterpretedValue !SymbolicTerm
  | ExpressionBlockForm EvaluatedExpressionBlock
  | ExpressionBlockTypeForm
  | DeclarationExpressionForm (DependentDeclaration Expression)
  | DeclarationExpressionTypeForm
  | SyntaxExpressionForm !CapturedSyntaxExpression
  | ExplicitForm EvaluatedExplicit
  | IntegerForm Integer
  | IntegerLimitForm IntegerLimit
  | BooleanForm DatraBoolean
  | NothingForm
  | JustForm !InterpretedValue
  | FormulationForm SomeSuperEllipsis
  | RangeForm EvaluatedRange
  | NaturalRangeForm EvaluatedNaturalRange
  | ValuedNaturalRangeForm EvaluatedValuedNaturalRange
  | IntegerRangeForm EvaluatedIntegerRange
  | ValuedIntegerRangeForm EvaluatedValuedIntegerRange
  | EitherForm EvaluatedEither
  | ArgumentativeMapForm [InterpretedValue] InterpretedValue
  | SkipForm InterpretedValue
  | RangeConcatenationForm
      [EvaluatedRange]
      (Maybe (InterpretedValue, InterpretedValue))
  | NonEmptyStringForm NonEmptyDatraString
  | StringFederationForm StringLang
  | StringTemplateForm (CompiledStringTemplate InterpretedValue)
  | IdentifierExpressionForm NonEmptyDatraString
  | IdentifierFederationForm NonEmptyStringLang
  | DependentDeclarationValueForm !EvaluatedDependentDeclarationValue
  | DependentSumForm CollectionDependentSum
  | CoalizationForm InterpretedValue
  | SequentialMapForm [InterpretedValue]
  | ExpansionMapForm InterpretedValue InterpretedValue
  | ConcatenatedMapForm InterpretedValue InterpretedValue
  | MapForm (Decision ())

-- | Orthogonal, non-nesting specification provenance carried on an
-- 'InterpretedValue' while 'interpretedStoredForm' always retains the
-- underlying source value's 'ValueForm'.
data ValueSpecification
  = DirectSpecification !EvaluatedSpecification
  | FederationSpecification !InterpretedValue !InterpretedValue ![InterpretedValue]

valueSpecificationTarget :: ValueSpecification -> InterpretedValue
valueSpecificationTarget spec = case spec of
  DirectSpecification evaluated -> evaluatedSpecificationTarget evaluated
  FederationSpecification _ target _ -> target

valueSpecificationSourceValue :: ValueSpecification -> InterpretedValue
valueSpecificationSourceValue spec = case spec of
  DirectSpecification evaluated -> evaluatedSpecificationSourceValue evaluated
  FederationSpecification source _ _ -> source

-- | Explicit top-level view forcing callers to distinguish unspecified values
-- from specified values instead of accidentally peeling or ignoring wrappers.
data ValueView
  = ExactValue !ValueForm
  | SpecifiedValue !ValueSpecification !ValueForm

data InsertionCapability
  = NoInsertion
  | ValidInsertion SomeSuperEllipsisInsertion
  | RejectedInsertion Range.SuperEllipsisRangeConcatError

data InterpretedMap = InterpretedMap
  { interpretedMapPageCount :: AtlasPageCount
  , interpretedMapFinalValues :: OrdinalSequence InterpretedValue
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
  { preparedDependentSlotHead :: Maybe Expression
  , preparedDependentSlotBinding :: !SlotBinding
  , preparedDependentSlotTarget :: InterpretedValue
  , preparedDependentSlotPositionalDomain :: InterpretedValue
  }

data PreparedDependentDeclaration
  = LiteralDeclarationBranch !NonEmptyDatraString
  | ParameterizedDeclarationBranch
      (NonEmpty PreparedDependentSlot)
      (CompiledStringTemplate InterpretedValue)

-- | One element of the common source C of a dependent declaration: the
-- selected alternative ordinal (0-based in written order), its prepared
-- branch, and the validated capture tuple in written slot order.
data DeclarationSourceWitness = DeclarationSourceWitness
  { sourceWitnessBranchOrdinal :: !BranchIndex
  , sourceWitnessBranch :: PreparedDependentDeclaration
  , sourceWitnessValues :: [InterpretedValue]
  }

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
  | PrimitiveFunctionInsertionKey PrimitiveFunctionBodyKind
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
-- produces a value. Its source name is projected lazily on presentation demand
-- inside 'Evaluation.Presentation'.
data DeclarationCanonicalWitness = DeclarationCanonicalWitness
  { canonicalWitnessOccurrence :: DeclarationOccurrence
  , canonicalWitnessSource :: DeclarationSourceWitness
  }

type DeclarationNameSelector = String
  -> Either InterpretingError (Maybe DeclarationSourceWitness)

-- | Lazy per-slot and whole-branch preparation cache for one branch of a
-- dependent declaration. 'branchSlotTargets' evaluates each capture slot's
-- target independently on demand so checking slot 0 never forces sibling
-- slots, while 'branchPrepared' reuses those exact slot thunks.
data PreparedBranchCache = PreparedBranchCache
  { branchSlotTargets :: [Either InterpretingError PreparedDependentSlot]
  , branchPrepared :: Either InterpretingError PreparedDependentDeclaration
  }

-- | Projections, name lookup, canonical evidence, and optional lazy
-- implementation memoization for one declaration. Every field stays
-- individually lazy so selecting one branch, checking an annotation, or
-- projecting a descriptor never forces sibling branches or bodies.
data DeclarationNameEvidence = DeclarationNameEvidence
  { declarationNameSelector :: DeclarationNameSelector
  , declarationBranchCaches :: [PreparedBranchCache]
  , declarationCanonicalEvidence :: Maybe (Either InterpretingError DeclarationCanonicalEvidence)
  , declarationMemoizedImplementation :: Maybe (Either InterpretingError InterpretedValue)
  }

data EvaluatedDependentDeclarationImplementation
  = InterpretedDependentDeclarationValue InterpretedValue
  | NativeDependentDeclarationHook NativeDeclarationHook

-- | One declaration branch after its capture schemas have been evaluated.
-- Native hooks produce 'DeclarationBranchForm'; interpreted implementations
-- stay semantically transparent as their own value.
data EvaluatedDependentDeclarationBranch = EvaluatedDependentDeclarationBranch
  { evaluatedDependentDeclarationBranchTemplate
      :: CompiledTemplateResult InterpretedValue
  , evaluatedDependentDeclarationBranchCaptures
      :: [PreparedDependentSlot]
  , evaluatedDependentDeclarationBranchImplementation
      :: EvaluatedDependentDeclarationImplementation
  }

-- | Runtime identity for one active lexical-scope chain. Identity is supplied
-- by the evaluator's deterministic occurrence path; activation itself owns no
-- mutable allocator.
data ScopeActivation = ScopeActivation !DynamicScopeLabel !(Maybe ScopeActivation)

data ConstantSlotTag
type ConstantId = SlotIndex ConstantSlotTag

-- | Vertex in a scope's sparse 'OrderGraph': either a lexical occurrence or
-- an interned concrete ordered constant.
data OrderPoint
  = OrderOccurrence !DeclarationOccurrence
  | OrderConstant !ConstantId
  deriving (Eq, Ord, Show)

-- | Opaque path-sensitive type refinements active in a lexical 'Scope'.
-- Constructors and fields stay private to 'Evaluation.Value.Types' and
-- 'Evaluation.Constraints'; all other modules observe only the opaque type.
data ScopeConstraints = ScopeConstraints
  { constraintRefinedTypes :: !(Map DeclarationOccurrence InterpretedValue)
  , constraintOrder :: !(OrderGraph OrderPoint)
  , constraintAtoms :: !(SlotMap AtomSlotTag SymbolicTerm)
  , constraintNextAtom :: !AtomId
  , constraintConstants :: !(SlotMap ConstantSlotTag InterpretedValue)
  , constraintNextConstant :: !ConstantId
  , constraintImplication :: !ImplicationStore
  }

emptyScopeConstraints :: ScopeConstraints
emptyScopeConstraints =
  ScopeConstraints Map.empty emptyOrderGraph emptySlotMap zeroSlot emptySlotMap zeroSlot emptyImplicationStore

scopeConstraintsAreEmpty :: ScopeConstraints -> Bool
scopeConstraintsAreEmpty constraints =
  Map.null (constraintRefinedTypes constraints)
    && orderGraphIsEmpty (constraintOrder constraints)
    && nullSlotMap (constraintAtoms constraints)
    && nullSlotMap (constraintConstants constraints)
    && implicationStoreIsEmpty (constraintImplication constraints)

-- | Opaque policy carried by a 'Scope' that lazily attaches per-declaration
-- 'DeclarationNameEvidence' whenever new declarations are tied or installed
-- in that scope. Automatically inherited by child scopes so frame/block
-- builders need no extra callback plumbing.
newtype DeclarationEvidencePolicy = DeclarationEvidencePolicy
  (ScopedDependentDeclaration -> Maybe DeclarationNameEvidence)

noDeclarationEvidence :: DeclarationEvidencePolicy
noDeclarationEvidence = DeclarationEvidencePolicy (const Nothing)

makeDeclarationEvidencePolicy
  :: (ScopedDependentDeclaration -> Maybe DeclarationNameEvidence)
  -> DeclarationEvidencePolicy
makeDeclarationEvidencePolicy = DeclarationEvidencePolicy

applyDeclarationEvidencePolicy
  :: DeclarationEvidencePolicy
  -> ScopedDependentDeclaration
  -> Maybe DeclarationNameEvidence
applyDeclarationEvidencePolicy (DeclarationEvidencePolicy build) = build

-- | A scope owns the declaration layers, path-sensitive refinements, lazy
-- evidence policy, and runtime authority active at one lexical point. Syntax
-- visibility uses the same layers.
data Scope = Scope
  { scopeDependentDeclarationLayers :: [DependentDeclarationLayer]
  , scopeRetainedDeclarationProviders :: [OpenedDeclarationProvider]
  , scopeActivation :: ScopeActivation
  , scopeNextDeclarationSlot :: SlotIndex DeclarationOccurrenceTag
  , scopeHandoff :: Maybe ScopeActivation
  , scopeConstraints :: !ScopeConstraints
  , scopeEvidencePolicy :: DeclarationEvidencePolicy
  }

-- | Whether a contextual binding targets the private indexed accessor
-- (@_this@/@_it@) or the depth-0 surface alias (@this@/@it@).
data ContextualTarget
  = ContextualPrivate
  | ContextualSurface
  deriving (Eq, Ord, Enum, Bounded, Show)

-- | Non-empty enclosing chain of lazy contextual value thunks (head = depth 0).
type ContextualChain = NonEmpty (Either InterpretingError InterpretedValue)

-- | Normalized runtime binding carried by a scoped declaration.
-- Eliminates raw modifier lists, value-less block bindings, non-@def@ type
-- annotations, and synthetic head expressions on parameter/contextual bindings.
data DependentDeclarationBinding
  = SourceDeclarationBinding !(BlockEntry Expression)
  | EvaluatedDeclarationBinding
      Expression
      (BlockDeclarationModifiers InterpretedValue)
      EvaluatedDependentDeclarationImplementation
  | BoundParameterBinding !(Maybe Expression) !BinderName !InterpretedValue
  | BoundSyntaxBinding !(Maybe Expression) !BinderName !Scope !Expression
  | ContextualDeclarationBinding !ContextualRole !ContextualTarget !ContextualChain
  | CapturePlaceholderBinding !Expression

-- | A declaration occurrence closes one binding over the ordinary and family
-- scopes at its lexical position, together with optional lazy per-declaration
-- evidence (branch slot caches, name selector, memoized implementation, and
-- canonical proof). There are no runtime-singleton or projected namespace
-- constructors.
data ScopedDependentDeclaration = ScopedDependentDeclaration
  { scopedDeclarationOccurrence :: DeclarationOccurrence
  , scopedDeclarationCapturedScope :: Scope
  , scopedDeclarationBinding :: DependentDeclarationBinding
  , scopedDeclarationEvidence :: Maybe DeclarationNameEvidence
  }

data ScopedDependentDeclarationBranch = ScopedDependentDeclarationBranch
  { scopedDependentDeclarationBranchDeclaration :: ScopedDependentDeclaration
  , scopedDependentDeclarationBranchValue :: DependentDeclarationBranch
  , scopedDependentDeclarationBranchProvider :: Maybe ProviderDepth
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

-- | Whether frame-wide pairwise name disjointness has been proved for the
-- group's value declarations. Orthogonal to per-declaration lazy caches.
data GroupAdmissionStatus
  = GroupUnchecked
  | GroupAdmitted
  deriving (Eq, Show)

-- | Lazy per-group lookup, occurrence, matcher, and flag index built once per
-- 'DeclarationGroup'. All fields are deliberately lazy so cyclic @let@/@this@
-- knot construction never forces the declaration list or unused projections.
data DeclarationGroupIndex = DeclarationGroupIndex
  { groupIndexNames :: PriorityKeyIndex NonEmptyDatraString StringLang ScopedDependentDeclaration
  , groupIndexBranches :: MatcherIndex ScopedDependentDeclarationBranch DeclarativeCapture
  , groupIndexByOccurrence :: Map DeclarationOccurrence ScopedDependentDeclaration
  , groupIndexHasProtected :: Bool
  , groupIndexHasForwardedSyntax :: Bool
  }

-- | Opaque declaration group carrying its admission status, member list, and
-- lazy 'DeclarationGroupIndex'. Constructed solely via 'makeDeclarationGroup'.
data DeclarationGroup = DeclarationGroup
  { declarationGroupAdmission :: !GroupAdmissionStatus
  , declarationGroupMemberList :: [ScopedDependentDeclaration]
  , declarationGroupIndex :: DeclarationGroupIndex
  }

-- | Opaque declaration-occurrence provenance tracking which lexical
-- declarations (e.g. existential @^T@ witnesses) restrict a value's scope
-- lifetime. Derived operations combine origins by set union without
-- overwriting outer occurrences with inner activation labels.
newtype ScopeProtection = ScopeProtection
  { scopeProtectionOccurrences :: Set DeclarationOccurrence
  }
  deriving (Eq, Show)

-- | Phase-2 deferred payload demand, separated at the type level from phase-1
-- membership and collision checks so callers cannot accidentally force a
-- member's payload while testing membership.
newtype LazyMember = LazyMember
  { demandNamedMember :: Either InterpretingError NamedMember
  }

-- | Pure value-level or declaration-level named namespace. 'namedNamespaceKeyDomain'
-- provides O(|k|) refutation before demanding payloads; 'namedNamespaceSelectMember'
-- establishes membership and collision before forcing member values, returning
-- unwrapped payloads at every leaf.
data NamedNamespace = NamedNamespace
  { namedNamespaceKeyDomain :: StringLang
  , namedNamespaceSelectMember
      :: NonEmptyDatraString -> Either InterpretingError (Maybe LazyMember)
  }

-- | Ordinal-indexed projection of named members reusing 'OrdinalSequence'.
type OrdinalMemberProjection =
  OrdinalSequence (Either InterpretingError (Maybe NamedMember))

-- | Whether a declaration family admits ordinal enumeration or must fall back
-- to descriptors (distinct from hard preparation failures).
data OrdinalAvailability
  = OrdinalAvailable OrdinalMemberProjection
  | OrdinalUnavailable InterpretingError

instance Semigroup OrdinalAvailability where
  OrdinalUnavailable err <> _ = OrdinalUnavailable err
  _ <> OrdinalUnavailable err = OrdinalUnavailable err
  OrdinalAvailable left <> OrdinalAvailable right =
    OrdinalAvailable (left <> right)

instance Monoid OrdinalAvailability where
  mempty = OrdinalAvailable mempty

-- | Enumeration capability attached only to enumerable families (declaration frames,
-- generic-mapped bounds, and tuple-evidenced dependent-sum elements).
data DeclarationFamilyEnumeration = DeclarationFamilyEnumeration
  { familyCollectionProjection :: Either InterpretingError OrdinalMemberProjection
  , familyOrdinalProjection :: Either InterpretingError OrdinalAvailability
  }

-- | Single opaque namespace authority on 'InterpretedValue', owning
-- O(|k|)-guarded named member lookup and optional ordinal enumeration.
-- Lexical provider 'DeclarationGroup's live separately on
-- 'annotationDeclarationGroup' so coalized and projected row maps can never
-- carry or impersonate lexical syntax providers.
data DependentDeclarationFamily = DependentDeclarationFamily
  { dependentDeclarationFamilyNamespace :: NamedNamespace
  , dependentDeclarationFamilyEnumeration :: Maybe DeclarationFamilyEnumeration
  }

-- | Primitive Atlas-map federation kinds understood by the interpreter.
data InterpretedAtlasMapFederationPrimitive
  = NaturalRangeAtlasMapFederation EvaluatedNaturalRange
  | ValuedNaturalRangeAtlasMapFederation EvaluatedValuedNaturalRange
  | IntegerRangeAtlasMapFederation EvaluatedIntegerRange
  | ValuedIntegerRangeAtlasMapFederation EvaluatedValuedIntegerRange
  | EitherAtlasMapFederation EvaluatedEither
  | DependentDeclarationAtlasMapFederation EvaluatedDependentDeclarationValue

type InterpretedAtlasMapFederation =
  AtlasMapFederationExpression
    InterpretedAtlasMapFederationPrimitive
    InterpretedMap

-- | How an evaluated value participates in Atlas-map operations and
-- federation inhabitation. Non-map values carry no dummy map, insertion,
-- federation, or length; total Atlas maps are always uniquely inhabited by
-- themselves with a singleton federation.
data ValueCarrier
  = NonMapCarrier (FederationInhabitation InterpretedValue)
  | TotalMapCarrier
      !InsertionCapability
      !InterpretedMap
      !InterpretedValueLength
      !(Maybe (OrdinalSequence (Either InterpretingError InterpretedValue)))
  | FederationMapCarrier
      !InsertionCapability
      !InterpretedMap
      !InterpretedAtlasMapFederation
      (FederationInhabitation InterpretedValue)
      !InterpretedValueLength
      !(Maybe (OrdinalSequence (Either InterpretingError InterpretedValue)))

-- | The single lazy map capability shared by product and sum generics. The
-- ordinal carrier is authoritative for access and concatenation; enumeration is
-- only its fair countable traversal, so it can never drift onto another family.
data CoalizedMapView = CoalizedMapView
  { coalizedMapOrdinalValue :: InterpretedValue
  , coalizedMapEnumeration :: OrdinalEnumeration
  }

-- | Single unified coalized-view state on 'ValueAnnotations':
--   * 'NoCoalizedView': ordinary value using its own carrier directly.
--   * 'SelfCoalizedEnumeration': value carries its own carrier plus a fair
--     ordinal enumeration (eliminating self-referential carrier cycles).
--   * 'ExternalCoalizedView': lazy/checked external ordinal view (e.g. generic
--     function map view or lazily-validated stream view), demanded only when
--     the map/family/coalized view is queried.
data CoalizedViewState
  = NoCoalizedView
  | SelfCoalizedEnumeration !OrdinalEnumeration
  | ExternalCoalizedView (Either InterpretingError (Maybe CoalizedMapView))

-- | Strictly orthogonal value provenance and capabilities, initialized once
-- via 'emptyValueAnnotations' and updated via 'modifyAnnotations'.
data ValueAnnotations = ValueAnnotations
  { annotationSpecification :: !(Maybe ValueSpecification)
  , annotationCanonicalWitness :: !(Maybe DeclarationCanonicalWitness)
  , annotationScopeProtection :: !(Maybe ScopeProtection)
  , annotationSpecificationTarget :: !(Maybe InterpretedValue)
  , annotationDeclarationGroup :: !(Maybe DeclarationGroup)
  , annotationDeclarationFamily :: !(Maybe DependentDeclarationFamily)
  , annotationCoalizedView :: !CoalizedViewState
  , annotationIntegerRangeDescription :: !(Maybe IntegerRangeDescription)
  }

emptyValueAnnotations :: ValueAnnotations
emptyValueAnnotations = ValueAnnotations
  { annotationSpecification = Nothing
  , annotationCanonicalWitness = Nothing
  , annotationScopeProtection = Nothing
  , annotationSpecificationTarget = Nothing
  , annotationDeclarationGroup = Nothing
  , annotationDeclarationFamily = Nothing
  , annotationCoalizedView = NoCoalizedView
  , annotationIntegerRangeDescription = Nothing
  }

data InterpretedValue = InterpretedValue
  { interpretedStoredForm :: !ValueForm
  , interpretedCarrier :: !ValueCarrier
  , interpretedSemantics :: !ValueSemantics
  , interpretedStructuralPublicContract :: Decision ()
  , interpretedAnnotations :: !ValueAnnotations
  }

-- | Evidence that a value's final Atlas page has a semantically meaningful
-- order type. This is distinct from map totality: lazy maps have a known
-- length, while function and template placeholder maps do not.
newtype Lengthable = Lengthable
  { lengthableOrderType :: Ordinal }

data InterpretedValueLength
  = DefinedInterpretedMapLength
  | IndeterminateInterpretedMapLength

data OrderedViewSpec
  = NoOrderedView
  | MapOrderedView
  | ExplicitOrderedView (OrdinalSequence (Either InterpretingError InterpretedValue))

evaluatedInputSemantics
  :: ScopedDependentDeclaration
  -> Maybe (Either NonEmptyStringLang Expression, [DeclarationModifier], ValueSemantics)
evaluatedInputSemantics scoped = case scopedDeclarationBinding scoped of
  EvaluatedDeclarationBinding headExpr mods (InterpretedDependentDeclarationValue value) ->
    Just (Right headExpr, blockModifiersToList mods, interpretedSemantics value)
  BoundParameterBinding _ binder value ->
    Just (Left (binderNameLanguage binder), [], interpretedSemantics value)
  _ -> Nothing

modifyAnnotations
  :: (ValueAnnotations -> ValueAnnotations)
  -> InterpretedValue
  -> InterpretedValue
modifyAnnotations update value = value
  { interpretedAnnotations = update (interpretedAnnotations value) }

updateValueForm :: ValueForm -> InterpretedValue -> InterpretedValue
updateValueForm form value = value
  { interpretedStoredForm = form
  , interpretedStructuralPublicContract =
      maybe (formPublicContract form) specificationPublicContract
        (interpretedSpecification value)
  }

interpretedSpecification :: InterpretedValue -> Maybe ValueSpecification
interpretedSpecification = annotationSpecification . interpretedAnnotations

interpretedCanonicalValueWitness :: InterpretedValue -> Maybe DeclarationCanonicalWitness
interpretedCanonicalValueWitness = annotationCanonicalWitness . interpretedAnnotations

interpretedScopeProtection :: InterpretedValue -> Maybe ScopeProtection
interpretedScopeProtection = annotationScopeProtection . interpretedAnnotations

interpretedSpecificationTargetEvidence :: InterpretedValue -> Maybe InterpretedValue
interpretedSpecificationTargetEvidence = annotationSpecificationTarget . interpretedAnnotations

interpretedIntegerRangeDescription :: InterpretedValue -> Maybe IntegerRangeDescription
interpretedIntegerRangeDescription = annotationIntegerRangeDescription . interpretedAnnotations

externalCoalizedOrdinalValue :: InterpretedValue -> Maybe InterpretedValue
externalCoalizedOrdinalValue value = case annotationCoalizedView (interpretedAnnotations value) of
  ExternalCoalizedView (Right (Just coalized)) -> Just (coalizedMapOrdinalValue coalized)
  _ -> Nothing

effectiveCarrier :: InterpretedValue -> ValueCarrier
effectiveCarrier value =
  maybe (interpretedCarrier value) interpretedCarrier (externalCoalizedOrdinalValue value)

interpretedInsertionCapability :: InterpretedValue -> InsertionCapability
interpretedInsertionCapability value = case effectiveCarrier value of
  NonMapCarrier _ -> NoInsertion
  TotalMapCarrier capability _ _ _ -> capability
  FederationMapCarrier capability _ _ _ _ _ -> capability

interpretedMap :: InterpretedValue -> InterpretedMap
interpretedMap value = case effectiveCarrier value of
  NonMapCarrier _ -> emptyInterpretedMap
  TotalMapCarrier _ valueMap _ _ -> valueMap
  FederationMapCarrier _ valueMap _ _ _ _ -> valueMap

interpretedAtlasMapFederation :: InterpretedValue -> InterpretedAtlasMapFederation
interpretedAtlasMapFederation value = case effectiveCarrier value of
  NonMapCarrier _ -> SingletonAtlasMapFederation emptyInterpretedMap
  TotalMapCarrier _ valueMap _ _ -> SingletonAtlasMapFederation valueMap
  FederationMapCarrier _ _ federation _ _ _ -> federation

interpretedTotalAtlasMap :: InterpretedValue -> Maybe InterpretedTotalAtlasMap
interpretedTotalAtlasMap value = case effectiveCarrier value of
  TotalMapCarrier _ valueMap _ _ -> Just (InterpretedTotalAtlasMap valueMap)
  _ -> Nothing

interpretedValueHasTotalMap :: InterpretedValue -> Bool
interpretedValueHasTotalMap = isJust . interpretedTotalAtlasMap

-- | Whether an evaluated value denotes the canonical empty map / empty string (@()@ / @""@).
isEmptyMap :: InterpretedValue -> Bool
isEmptyMap value = case effectiveCarrier value of
  TotalMapCarrier _ valueMap _ _ ->
    isEmptyPages (interpretedMapPageCount valueMap)
      && interpretedSemantics value == MapSemantics emptyAtlasPages []
  _ -> False

interpretedTypeFamily :: InterpretedValue -> DatraTypeFamily
interpretedTypeFamily value
  | isJust (interpretedSpecification value) = StructuralTypeFamily
  | otherwise = case interpretedStoredForm value of
      PrimitiveTypeForm kind -> PrimitiveTypeFamily kind
      FunctionForm fn
        | PrimitiveFunctionBody {} <- functionKind fn ->
            PrimitiveTypeFamily PrimitiveFunctionBodyPrimitive
        | otherwise -> FunctionTypeFamily
      DeclarationBranchForm _ _ -> StructuralTypeFamily
      InhabitantForm bound _ -> interpretedTypeFamily bound
      ExpressionBlockForm _ -> ExpressionBlockTypeFamily
      ExpressionBlockTypeForm -> ExpressionBlockTypeFamily
      DeclarationExpressionForm _ -> DeclarationExpressionTypeFamily
      DeclarationExpressionTypeForm -> DeclarationExpressionTypeFamily
      SyntaxExpressionForm _ -> PrimitiveTypeFamily (SyntaxPrimitive ExpressionAST)
      CoalizationForm operand -> interpretedTypeFamily operand
      SkipForm payload -> interpretedTypeFamily payload
      _ -> StructuralTypeFamily

interpretedValueKind :: InterpretedValue -> InterpretedValueKind
interpretedValueKind value
  | Just _ <- interpretedSpecification value =
      SpecificationValueKind
  | otherwise = case valueSourceForm value of
      NeverForm -> MapValueKind
      PrimitiveTypeForm (SyntaxPrimitive _) -> FunctionValueKind
      PrimitiveTypeForm _ -> RangeValueKind
      FunctionForm _ -> FunctionValueKind
      DeclarationBranchForm _ _ -> FunctionValueKind
      InhabitantForm bound _ -> interpretedValueKind bound
      ExpressionBlockForm _ -> ExpressionBlockValueKind
      ExpressionBlockTypeForm -> ExpressionBlockValueKind
      DeclarationExpressionForm _ -> DeclarationExpressionValueKind
      DeclarationExpressionTypeForm -> DeclarationExpressionValueKind
      SyntaxExpressionForm _ -> DeclarationExpressionValueKind
      ExplicitForm (EvaluatedExplicit _ NaturalOrigin _) -> NaturalValueKind
      ExplicitForm _ -> ExplicitOrdinalValueKind
      IntegerForm _ -> IntegerValueKind
      IntegerLimitForm _ -> IntegerValueKind
      BooleanForm _ -> BooleanValueKind
      NothingForm -> MapValueKind
      JustForm inner -> interpretedValueKind inner
      FormulationForm _ -> FormulationValueKind
      RangeForm _ -> RangeValueKind
      NaturalRangeForm _ -> RangeValueKind
      ValuedNaturalRangeForm _ -> RangeValueKind
      IntegerRangeForm _ -> RangeValueKind
      ValuedIntegerRangeForm _ -> RangeValueKind
      EitherForm _ -> EitherValueKind
      ArgumentativeMapForm _ _ -> MapValueKind
      SkipForm _ -> FormulationValueKind
      RangeConcatenationForm _ _ -> RangeConcatenationValueKind
      NonEmptyStringForm _ -> AsciiStringValueKind
      StringFederationForm _ -> MapValueKind
      StringTemplateForm _ -> AsciiStringValueKind
      IdentifierExpressionForm _ -> IdentifierExpressionValueKind
      IdentifierFederationForm _ -> IdentifierExpressionValueKind
      DependentDeclarationValueForm _ -> DependentArgumentTypeValueKind
      DependentSumForm _ -> MapValueKind
      CoalizationForm _ -> MapValueKind
      SequentialMapForm _ -> MapValueKind
      ExpansionMapForm _ _ -> MapValueKind
      ConcatenatedMapForm _ _ -> MapValueKind
      MapForm _ -> MapValueKind

-- | Structural invariant: open type forms, native declaration branches, and
-- empty forms can never denote a single total atlas map, preventing accidental
-- singleton classification.
formAllowsTotalMap :: ValueForm -> Bool
formAllowsTotalMap form = case form of
  NeverForm -> False
  PrimitiveTypeForm _ -> False
  DeclarationBranchForm _ _ -> False
  InhabitantForm _ _ -> False
  ExpressionBlockTypeForm -> False
  DeclarationExpressionTypeForm -> False
  DependentSumForm _ -> False
  _ -> True

buildValue :: ValueForm -> ValueCarrier -> ValueSemantics -> InterpretedValue
buildValue form carrier semantics = InterpretedValue
  { interpretedStoredForm = form
  , interpretedCarrier = normalizedCarrier
  , interpretedSemantics = semantics
  , interpretedStructuralPublicContract = formPublicContract form
  , interpretedAnnotations = emptyValueAnnotations
  }
  where
    normalizedCarrier = case carrier of
      TotalMapCarrier {} | not (formAllowsTotalMap form) ->
        NonMapCarrier UnknownInhabitation
      _ -> carrier

-- | O(1) structural check for whether a semantic result contract's complete
-- representation is closed and public (inductively maintained at value
-- construction without traversal or fuel; lazy maps are never forced).
decideClosedPublicResultContract :: InterpretedValue -> Decision ()
decideClosedPublicResultContract value
  | isJust (interpretedScopeProtection value) = DecisionRefuted
  | otherwise = interpretedStructuralPublicContract value

lazyOrderContract :: Ordinal -> Decision ()
lazyOrderContract orderType =
  maybe DecisionRefuted (const DecisionUndecidable) (naturalAtOrdinal orderType)

formPublicContract :: ValueForm -> Decision ()
formPublicContract form = case form of
  NeverForm -> DecisionProved ()
  PrimitiveTypeForm OrdinalPrimitive -> DecisionProved ()
  PrimitiveTypeForm (RangePrimitive _) -> DecisionProved ()
  PrimitiveTypeForm _ -> DecisionRefuted
  FunctionForm _ -> DecisionRefuted
  DeclarationBranchForm _ _ -> DecisionRefuted
  InhabitantForm _ _ -> DecisionRefuted
  ExpressionBlockForm _ -> DecisionRefuted
  ExpressionBlockTypeForm -> DecisionRefuted
  DeclarationExpressionForm _ -> DecisionRefuted
  DeclarationExpressionTypeForm -> DecisionRefuted
  SyntaxExpressionForm _ -> DecisionRefuted
  ExplicitForm _ -> DecisionProved ()
  IntegerForm _ -> DecisionProved ()
  IntegerLimitForm _ -> DecisionProved ()
  BooleanForm _ -> DecisionProved ()
  NothingForm -> DecisionProved ()
  JustForm inner -> decideClosedPublicResultContract inner
  FormulationForm _ -> DecisionRefuted
  RangeForm _ -> DecisionProved ()
  NaturalRangeForm _ -> DecisionProved ()
  ValuedNaturalRangeForm _ -> DecisionProved ()
  IntegerRangeForm _ -> DecisionProved ()
  ValuedIntegerRangeForm _ -> DecisionProved ()
  EitherForm alternatives ->
    decideClosedPublicResultContract (evaluatedEitherLeft alternatives)
      <> decideClosedPublicResultContract (evaluatedEitherRight alternatives)
  ArgumentativeMapForm members _ ->
    foldMap decideClosedPublicResultContract members
  SkipForm _ -> DecisionRefuted
  RangeConcatenationForm _ _ -> DecisionProved ()
  NonEmptyStringForm _ -> DecisionProved ()
  StringFederationForm _ -> DecisionProved ()
  StringTemplateForm _ -> DecisionRefuted
  IdentifierExpressionForm _ -> DecisionProved ()
  IdentifierFederationForm _ -> DecisionProved ()
  DependentDeclarationValueForm decl ->
    let depComparable rule = maybe True (\v -> valuesProveEqual v v) (ruleDependence rule)
    in if depComparable (evaluatedDeclHead decl) && depComparable (evaluatedDeclBody decl)
        then decideClosedPublicResultContract (declarationEffectivePayload decl)
        else DecisionRefuted
  DependentSumForm dependent ->
    case collectionKind dependent of
      ListDependentSum elementType ->
        decideClosedPublicResultContract elementType
      StreamDependentSum _ -> DecisionRefuted
  CoalizationForm inner -> decideClosedPublicResultContract inner
  SequentialMapForm members ->
    foldMap decideClosedPublicResultContract members
  ExpansionMapForm left right ->
    decideClosedPublicResultContract left
      <> decideClosedPublicResultContract right
  ConcatenatedMapForm left right ->
    decideClosedPublicResultContract left
      <> decideClosedPublicResultContract right
  MapForm contract -> contract

specificationPublicContract :: ValueSpecification -> Decision ()
specificationPublicContract spec = case spec of
  DirectSpecification evaluated ->
    decideClosedPublicResultContract (evaluatedSpecificationTarget evaluated)
  FederationSpecification _ target branches ->
    decideClosedPublicResultContract target
      <> foldMap decideClosedPublicResultContract branches

valueView :: InterpretedValue -> ValueView
valueView value = case interpretedSpecification value of
  Nothing -> ExactValue (interpretedStoredForm value)
  Just spec -> SpecifiedValue spec (interpretedStoredForm value)

exactValueForm :: InterpretedValue -> Maybe ValueForm
exactValueForm value = case interpretedSpecification value of
  Nothing -> Just (interpretedStoredForm value)
  Just _ -> Nothing

valueSourceForm :: InterpretedValue -> ValueForm
valueSourceForm = interpretedStoredForm

valueFederation :: InterpretedValue -> InterpretedValue
valueFederation value =
  maybe value valueSpecificationTarget (interpretedSpecification value)

valueFederationForm :: InterpretedValue -> ValueForm
valueFederationForm = valueSourceForm . valueFederation

makeOpaqueSingletonValue
  :: ValueForm
  -> ValueSemantics
  -> InterpretedValue
makeOpaqueSingletonValue form =
  buildValue
    form
    (TotalMapCarrier NoInsertion emptyInterpretedMap DefinedInterpretedMapLength Nothing)

makeOpenTypeValue
  :: ValueForm
  -> ValueSemantics
  -> InterpretedValue
makeOpenTypeValue form =
  makeOpaqueFederationValue form UnknownInhabitation

makeOpaqueFederationValue
  :: ValueForm
  -> FederationInhabitation InterpretedValue
  -> ValueSemantics
  -> InterpretedValue
makeOpaqueFederationValue form inhabitation =
  buildValue form (NonMapCarrier inhabitation)

makeTotalAtlasMapValue
  :: ValueForm
  -> InsertionCapability
  -> InterpretedMap
  -> ValueSemantics
  -> InterpretedValue
makeTotalAtlasMapValue form capability valueMap =
  makeTotalMapValue form capability valueMap DefinedInterpretedMapLength MapOrderedView

makeTotalMapValue
  :: ValueForm
  -> InsertionCapability
  -> InterpretedMap
  -> InterpretedValueLength
  -> OrderedViewSpec
  -> ValueSemantics
  -> InterpretedValue
makeTotalMapValue form capability valueMap lengthCapability orderedSpec =
  buildValue
    form
    (TotalMapCarrier capability valueMap lengthCapability (resolveOrderedView valueMap orderedSpec))

makeFederationMapValue
  :: ValueForm
  -> InsertionCapability
  -> InterpretedMap
  -> InterpretedAtlasMapFederation
  -> FederationInhabitation InterpretedValue
  -> InterpretedValueLength
  -> OrderedViewSpec
  -> ValueSemantics
  -> InterpretedValue
makeFederationMapValue form capability valueMap federation inhabitation lengthCapability orderedSpec =
  buildValue
    form
    (FederationMapCarrier capability valueMap federation inhabitation lengthCapability
      (resolveOrderedView valueMap orderedSpec))

neverValue :: InterpretedValue
neverValue =
  makeFederationMapValue
    NeverForm
    NoInsertion
    emptyInterpretedMap
    (SingletonAtlasMapFederation emptyInterpretedMap)
    Uninhabited
    DefinedInterpretedMapLength
    NoOrderedView
    NeverSemantics

-- | Construct an open inhabitant of @bound@ carrying its occurrence-resolved
-- 'SymbolicTerm' provenance. Collapses 'Never' to 'neverValue' and any
-- uniquely inhabited federation (e.g. a singleton refinement @x = 0@) to its
-- concrete inhabitant directly.
makeInhabitantValue :: InterpretedValue -> SymbolicTerm -> InterpretedValue
makeInhabitantValue bound term = case exactValueForm bound of
  Just NeverForm -> neverValue
  _ -> case carrierUniqueInhabitant bound of
    Just concrete -> concrete
    Nothing ->
      makeOpaqueFederationValue
        (InhabitantForm bound term)
        UnknownInhabitation
        (InhabitantSemantics (fmap interpretedSemantics term))
  where
    carrierUniqueInhabitant value = case exactValueForm value of
      Just (InhabitantForm _ _) -> Nothing
      Just (FunctionForm fn)
        | CallableFunction _ _ _ _ _ _ (Just _) _ <- functionKind fn -> Nothing
      _ -> case effectiveCarrier value of
        NonMapCarrier inhabitation -> uniqueInhabitantFrom inhabitation
        TotalMapCarrier {} -> Just value
        FederationMapCarrier _ _ _ inhabitation _ _ -> uniqueInhabitantFrom inhabitation

makeOccurrenceInhabitant
  :: DeclarationOccurrence
  -> InterpretedValue
  -> InterpretedValue
makeOccurrenceInhabitant occ bound =
  makeInhabitantValue bound (SymbolicOccurrence occ)

interpretedInhabitant :: InterpretedValue -> Maybe (InterpretedValue, SymbolicTerm)
interpretedInhabitant value = case valueView value of
  ExactValue (InhabitantForm bound term) -> Just (bound, term)
  SpecifiedValue (DirectSpecification spec) _ ->
    (\(_, term) -> (evaluatedSpecificationTarget spec, term))
      <$> interpretedInhabitant (evaluatedSpecificationSourceValue spec)
  _ -> Nothing

inhabitantBound :: InterpretedValue -> InterpretedValue
inhabitantBound value = maybe value fst (interpretedInhabitant value)

symbolicTermOf :: InterpretedValue -> SymbolicTerm
symbolicTermOf value = maybe (SymbolicConstant value) snd (interpretedInhabitant value)

symbolicTermFreeOccurrences :: SymbolicTerm -> Set DeclarationOccurrence
symbolicTermFreeOccurrences = go
  where
    go term = case term of
      SymbolicOccurrence occ -> Set.singleton occ
      SymbolicConstant val -> valueFreeOccurrences val
      SymbolicNegate a -> go a
      SymbolicAdd a b -> Set.union (go a) (go b)
      SymbolicSub a b -> Set.union (go a) (go b)
      SymbolicMul a b -> Set.union (go a) (go b)
      SymbolicSubfederation a t -> Set.union (go a) (valueFreeOccurrences t)
      SymbolicEqual a b -> Set.union (go a) (go b)
      SymbolicLessThan a b -> Set.union (go a) (go b)
      SymbolicLessOrEqual a b -> Set.union (go a) (go b)
      SymbolicNot a -> go a
      SymbolicAnd a b -> Set.union (go a) (go b)
      SymbolicOr a b -> Set.union (go a) (go b)
      SymbolicIf c t e -> Set.unions [go c, go t, go e]
      SymbolicApplication f a -> Set.union (go f) (go a)

isNeverValue :: InterpretedValue -> Bool
isNeverValue value = case exactValueForm value of
  Just NeverForm -> True
  _ -> False

-- | Whether every inhabitant of @bound@ is guaranteed to be a single total
-- value rather than a multi-inhabitant federation (ruling out @Any@, primitive
-- meta-types, index ranges, unresolved functions, and containers holding them).
federationHasAtomicInhabitants :: InterpretedValue -> Bool
federationHasAtomicInhabitants bound = case valueFederationForm bound of
  EitherForm (EvaluatedEither l r) ->
    federationHasAtomicInhabitants l && federationHasAtomicInhabitants r
  JustForm inner -> federationHasAtomicInhabitants inner
  CoalizationForm inner -> federationHasAtomicInhabitants inner
  SequentialMapForm members -> all federationHasAtomicInhabitants members
  ArgumentativeMapForm members _ -> all federationHasAtomicInhabitants members
  ExpansionMapForm l r ->
    federationHasAtomicInhabitants l && federationHasAtomicInhabitants r
  ConcatenatedMapForm l r ->
    federationHasAtomicInhabitants l && federationHasAtomicInhabitants r
  PrimitiveTypeForm _ -> False
  FunctionForm _ -> False
  DependentDeclarationValueForm _ -> False
  NaturalRangeForm _ -> False
  IntegerRangeForm _ -> False
  RangeForm _ -> False
  RangeConcatenationForm _ _ -> False
  _ -> True

valueFreeOccurrences :: InterpretedValue -> Set DeclarationOccurrence
valueFreeOccurrences value = case valueView value of
  SpecifiedValue (DirectSpecification spec) _ ->
    valueFreeOccurrences (evaluatedSpecificationSourceValue spec)
  SpecifiedValue (FederationSpecification {}) _ -> Set.empty
  ExactValue form -> case form of
    InhabitantForm _ term -> symbolicTermFreeOccurrences term
    JustForm inner -> valueFreeOccurrences inner
    EitherForm alts ->
      Set.union (valueFreeOccurrences (evaluatedEitherLeft alts))
        (valueFreeOccurrences (evaluatedEitherRight alts))
    SequentialMapForm members -> foldMap valueFreeOccurrences members
    ArgumentativeMapForm members _ -> foldMap valueFreeOccurrences members
    ExpansionMapForm l r -> Set.union (valueFreeOccurrences l) (valueFreeOccurrences r)
    ConcatenatedMapForm l r -> Set.union (valueFreeOccurrences l) (valueFreeOccurrences r)
    CoalizationForm inner -> valueFreeOccurrences inner
    DependentDeclarationValueForm decl ->
      valueFreeOccurrences (declarationEffectivePayload decl)
    _ -> Set.empty

valueContainsOpenInhabitant :: InterpretedValue -> Bool
valueContainsOpenInhabitant = not . Set.null . valueFreeOccurrences

primitiveTypeValue :: PrimitiveType -> InterpretedValue
primitiveTypeValue kind = makeOpenTypeValue
  (PrimitiveTypeForm kind)
  (PrimitiveTypeSemantics kind)

anyTypeValue, ordinalTypeValue, rangeTypeValue, valuedRangeTypeValue :: InterpretedValue
anyTypeValue = primitiveTypeValue AnyPrimitive
ordinalTypeValue = primitiveTypeValue OrdinalPrimitive
rangeTypeValue = rangePrimitiveTypeValue IntegerRangeKind
valuedRangeTypeValue = rangePrimitiveTypeValue ValuedIntegerRangeKind

rangePrimitiveTypeValue :: IntegerRangeKind -> InterpretedValue
rangePrimitiveTypeValue = primitiveTypeValue . RangePrimitive

syntaxCategoryTypeValue :: SyntaxCategory -> InterpretedValue
syntaxCategoryTypeValue = primitiveTypeValue . SyntaxPrimitive

emptyInterpretedMap :: InterpretedMap
emptyInterpretedMap = InterpretedMap
  emptyAtlasPages
  emptyOrdinalSequence
  (const (Right Nothing))
  []

singletonMap :: ValueSemantics -> InterpretedValue -> InterpretedMap
singletonMap semantics value =
  InterpretedMap
    singleAtlasPage
    (singletonOrdinalSequence value)
    (Right . ordinalSequenceValueAt (singletonOrdinalSequence value))
    [semantics]

interpretedMapFinalOrderType :: InterpretedMap -> Ordinal
interpretedMapFinalOrderType =
  ordinalSequenceOrderType . interpretedMapFinalValues

interpretedMapValueAt
  :: InterpretedMap
  -> Ordinal
  -> Maybe InterpretedValue
interpretedMapValueAt = ordinalSequenceValueAt . interpretedMapFinalValues

interpretedMapValueAtChecked
  :: InterpretedMap
  -> Ordinal
  -> Either InterpretingError (Maybe InterpretedValue)
interpretedMapValueAtChecked = interpretedMapCheckedValueAt

mapOrderedSequence
  :: InterpretedMap
  -> OrdinalSequence (Either InterpretingError InterpretedValue)
mapOrderedSequence valueMap =
  OrdinalSequence (interpretedMapFinalOrderType valueMap)
    (sequence . interpretedMapValueAtChecked valueMap)

resolveOrderedView
  :: InterpretedMap
  -> OrderedViewSpec
  -> Maybe (OrdinalSequence (Either InterpretingError InterpretedValue))
resolveOrderedView valueMap orderedSpec = case orderedSpec of
  NoOrderedView -> Nothing
  MapOrderedView -> Just (mapOrderedSequence valueMap)
  ExplicitOrderedView seqView -> Just seqView
