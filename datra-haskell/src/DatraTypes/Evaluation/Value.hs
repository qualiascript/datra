{-# LANGUAGE DeriveTraversable #-}
{-# LANGUAGE GADTs #-}

-- | Internal runtime representation shared by DatraTypes evaluation modules.
-- Constructors stay internal; the public 'DatraTypes' module exposes only the
-- observations and checked operations needed by the AST interpreter.
module Evaluation.Value
  ( AtlasPageCountTag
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
  , SyntaxCategory (..)
  , IntegerRangeKind (..)
  , PrimitiveType (..)
  , DatraTypeFamily (..)
  , NamePrivacy (..)
  , BinderName
  , makeBinderName
  , binderNameLanguage
  , binderNamePrivacy
  , SlotNameRequirement (..)
  , NamedSlotBinding (..)
  , namedSlotBinder
  , namedSlotRequirement
  , namedSlotIsOptional
  , namedSlotIsPrivate
  , foldNamedSlotBinding
  , SlotBinding (..)
  , slotBindingNamed
  , slotBindingName
  , slotBindingIsOptional
  , slotBindingIsPrivate
  , ParameterSlotTag
  , ParameterSlotIndex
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
  , PrimitiveFunctionBodyKind (..)
  , FunctionBodyIdentity
  , makeClosedBlockBody
  , makePrimitiveFunctionBodyIdentity
  , opaqueFunctionBodyIdentity
  , functionBodyClosedBlock
  , functionBodyHasEqualityEvidence
  , FunctionInvoker
  , CodomainValidation (..)
  , FunctionKind (..)
  , EvaluatedFunction (..)
  , functionSyntax
  , functionPrepare
  , functionIsValue
  , functionInvoker
  , functionValidatesResult
  , functionBodyIdentity
  , functionClosedBlock
  , functionHasEqualityEvidence
  , functionSignatureAttach
  , functionInverse
  , CompiledTemplateResult
  , NonEmptyStringLang
  , functionSyntaxEquivalent
  , makeFunctionValue
  , makeFunctionSignatureValue
  , makeCallableFunctionValue
  , makeTemplateCallableValue
  , attachPrimitiveBodyToSignature
  , refineFunctionValue
  , withFunctionSyntax
  , makePrimitiveFunctionBody
  , interpretedFunctionBody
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
  , evaluatedExpressionBlockClosure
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
  , valuesProveEqual
  , decideValueEquality
  , canonicalResultsProveEqual
  , decideCanonicalEquality
  , CollectionDependentSumKind (..)
  , CollectionDependentSum (..)
  , ExistentialPackageView (..)
  , DependentSumView (..)
  , dependentSumSpecify
  , collectionDependentSumView
  , InterpretedTotalAtlasMap (..)
  , EvaluatedAtlasMapFederationMember (..)
  , EvaluatedSpecification (..)
  , ValueForm (..)
  , ValueSpecification (..)
  , valueSpecificationTarget
  , valueSpecificationSourceValue
  , ValueView (..)
  , ValuePresentation (..)
  , SomeSuperEllipsisInsertion
  , InsertionCapability (..)
  , OrdinalSequence (..)
  , InterpretedMap (..)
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
  , LazyMember (..)
  , NamedNamespace (..)
  , OrdinalMemberProjection
  , OrdinalAvailability (..)
  , DeclarationFamilyEnumeration (..)
  , DependentDeclarationFamily (..)
  , makeDependentDeclarationBranchValue
  , dependentDeclarationBranchApplication
  , withDependentDeclarationFamily
  , InterpretedAtlasMapFederationPrimitive (..)
  , InterpretedAtlasMapFederation
  , IntegerLimit (..)
  , RangeDirection (..)
  , IntegerRangeEndpoint (..)
  , IntegerRangeDescription (..)
  , ValueSemantics (..)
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
  , Scope (..)
  , ScopeHandoff (..)
  , ContextualTarget (..)
  , ContextualEntry (..)
  , ContextualChain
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
  , InterpretedValueLength (..)
  , OrderedViewSpec (..)
  , lengthableOrderType
  , interpretedLengthable
  , makeOpaqueFederationValue
  , makeTotalAtlasMapValue
  , makeTotalMapValue
  , makeFederationMapValue
  , makeSpecifiedValue
  , neverValue
  , isEmptyMap
  , interpretedScopeProtection
  , protectInterpretedValue
  , inheritScopeProtection
  , withoutScopeProtection
  , decideClosedPublicResultContract
  , lazyOrderContract
  , makeListDependentSumValue
  , makeStreamDependentSumValue
  , makeExistentialPackageView
  , dependentSumView
  , dependentSumElementType
  , hasDependentArgumentFamily
  , withSpecificationTargetEvidence
  , orderedAtlasMapView
  , CoalizedMapView (..)
  , withCoalizedMapView
  , withDeferredCoalizedMapView
  , withSelfCoalizedEnumeration
  , interpretedCoalizedMapView
  , interpretedCoalizedMapViewChecked
  , mapCollectionDependentSumAccess
  , makeLazyMapValue
  , makeCheckedLazyMapValue
  , valueView
  , exactValueForm
  , valueSourceForm
  , valueFederation
  , valueFederationForm
  , interpretedSpecification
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
  , interpretedTypeFamily
  , interpretedValueHasTotalMap
  , interpretedValueInhabitation
  , uniqueInhabitant
  , requireNonSingletonTypeAnnotation
  , interpretedCanonicalResult
  , interpretedSemanticResult
  , isNothingValue
  , isSpecifiedNothing
  , makeJustValue
  , MaybeInclusionStep (..)
  , stepMaybeInclusion
  , justUnderlying
  , maybeUnderlying
  , withCanonicalValueWitness
  , interpretedValueKind
  , interpretedStringTemplate
  , interpretedDependentDeclarationFamily
  , interpretedExplicitOrdinal
  , interpretedSpecificationTargetEvidence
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
  , emptyOrdinalSequence
  , singletonOrdinalSequence
  , appendOrdinalSequence
  , ordinalSequenceFromList
  , appendSomeSuperEllipsisInsertion
  ) where

import Control.Applicative ((<|>))
import Control.Monad (guard)
import BooleanType (DatraBoolean (..))
import AtlasMapFederationExpression
  ( AtlasMapFederationExpression (SingletonAtlasMapFederation) )
import Data.List.NonEmpty (NonEmpty)
import Data.List.NonEmpty qualified as NonEmpty
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (isJust, isNothing, mapMaybe)
import DatraLanguage.AST
  ( BranchIndex
  , DeclarationModifier
  , DependentDeclaration
  , Expression
  , SimpleIdentifierString (..)
  , normalizeExpression
  )
import DatraLanguage.ConcreteSyntax (privateIdentifierPrefixByte)
import DatraTypes.EvaluationIdentity
import DatraTypes.ExpressionBlock (ExpressionBlock)
import DatraTypes.FunctionType (GenericBinderIndex)
import DatraTypes.NativeDeclarationHook (NativeDeclarationHook)
import DatraLanguage.ContextualRole (ContextualRole)
import DatraLanguage.DependentDeclaration
  ( BlockDeclarationModifiers
  , BlockEntry
  , blockModifiersToList
  )
import DatraLanguage.SlotIndex (SlotIndex, slotOffset, zipExact)
import DatraTypes.Strings.Internal.Lang
  ( NonEmptyStringLang
  , StringLang
  , langIsEmpty
  , nonEmptyLangStartsWithByte
  )
import DatraTypes.Strings.Internal.Template
  ( CompiledStringTemplate
  , CompiledTemplateResult (..)
  , CompiledTemplateSegment (..)
  , compiledTemplateResultSegments
  )
import DatraTypes.Strings.Internal.Text (NonEmptyDatraString)
import Evaluation.Inhabitation
  ( FederationInhabitation (..)
  , uniqueInhabitantFrom
  )
import Evaluation.Specification.Decision (Decision (..), decideAll, mapDecision)
import DatraTypes.Scope.Protection (ScopeHandoffDecision)
import DatraOrdinal
  ( Ordinal
  , isZeroOrdinal
  , naturalAtOrdinal
  , ordinalLT
  )
import OrdinalEnumeration
  ( OrdinalEnumeration
  , ordinalEnumeration
  , ordinalEnumerationPositions
  )
import Evaluation.Error
  ( CallPreparationFailure
  , InterpretedValueKind (..)
  , InterpretingError (..)
  )
import Evaluation.DatraType
import Evaluation.Value.Semantics
import OrdinalSequence
  ( OrdinalSequence (..)
  , appendOrdinalSequence
  , emptyOrdinalSequence
  , ordinalSequenceFromList
  , singletonOrdinalSequence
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
    :: FormulationLevel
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
declarationIsOptional = (== OptionalSlotName) . declarationHeadRequirement

-- | Whether a declaration specification matched a fixed single-literal target
-- (delegating projections to the underlying member) or selected one name from
-- a multi-name / @it@-dependent head (projecting @[selectedName, underlying]@).
data DeclarationMemberKind
  = FixedNameDeclarationMember
  | SelectedNameDeclarationMember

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

dependentSumSpecify
  :: DependentSumView
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
dependentSumSpecify (CollectionSumView c) = collectionSpecify c
dependentSumSpecify (ExistentialSumView e) = existentialSpecify e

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
  | EvaluatedDependentDeclarationMember
      !DeclarationMemberKind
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

-- | Construct an opaque 'BinderName', precomputing its structural privacy once
-- via universal underscore-prefix inclusion.
makeBinderName :: NonEmptyStringLang -> BinderName
makeBinderName lang =
  BinderName
    { binderNameLanguage = lang
    , binderNamePrivacy =
        if nonEmptyLangStartsWithByte privateIdentifierPrefixByte lang
          then PrivateName
          else PublicName
    }

-- | Opaque validated named slot binding. Enforces that private names can
-- never be optional at construction time ('makeNamedSlotBinding').
data NamedSlotBinding
  = PrivateNamedSlot !BinderName
  | PublicNamedSlot !BinderName !SlotNameRequirement
  deriving (Show)

namedSlotBinder :: NamedSlotBinding -> BinderName
namedSlotBinder (PrivateNamedSlot binder) = binder
namedSlotBinder (PublicNamedSlot binder _) = binder

namedSlotRequirement :: NamedSlotBinding -> SlotNameRequirement
namedSlotRequirement (PrivateNamedSlot _) = RequiredSlotName
namedSlotRequirement (PublicNamedSlot _ req) = req

namedSlotIsOptional :: NamedSlotBinding -> Bool
namedSlotIsOptional (PublicNamedSlot _ OptionalSlotName) = True
namedSlotIsOptional _ = False

namedSlotIsPrivate :: NamedSlotBinding -> Bool
namedSlotIsPrivate (PrivateNamedSlot _) = True
namedSlotIsPrivate _ = False

foldNamedSlotBinding
  :: (BinderName -> a)
  -> (BinderName -> SlotNameRequirement -> a)
  -> NamedSlotBinding
  -> a
foldNamedSlotBinding onPrivate onPublic binding = case binding of
  PrivateNamedSlot binder -> onPrivate binder
  PublicNamedSlot binder req -> onPublic binder req

-- | Single semantic authority for how a parameter or declaration capture slot
-- binds its name. Illegal combinations (optional unnamed or optional private
-- slots) are unrepresentable by construction.
data SlotBinding
  = UnnamedSlot
  | NamedSlot !NamedSlotBinding
  deriving (Show)

slotBindingNamed :: SlotBinding -> Maybe NamedSlotBinding
slotBindingNamed UnnamedSlot = Nothing
slotBindingNamed (NamedSlot named) = Just named

slotBindingName :: SlotBinding -> Maybe BinderName
slotBindingName = fmap namedSlotBinder . slotBindingNamed

slotBindingIsOptional :: SlotBinding -> Bool
slotBindingIsOptional = maybe False namedSlotIsOptional . slotBindingNamed

slotBindingIsPrivate :: SlotBinding -> Bool
slotBindingIsPrivate = maybe False namedSlotIsPrivate . slotBindingNamed

data ParameterSlotTag

type ParameterSlotIndex = SlotIndex ParameterSlotTag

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
-- which governed that result.  Generic functions may evaluate their codomain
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

-- | Sum over function roles so impossible combinations (a function type with
-- closed-block inputs, existential views, or an invoker; a primitive body with
-- syntax or existential views; or a callable with @attachBlock@) are
-- unrepresentable at the type level.
data FunctionKind
  = FunctionSignature
      Expression
      (InterpretedValue -> Either CallPreparationFailure PreparedFunctionArgument)
      (Maybe (EvaluatedExpressionBlock -> Either InterpretingError InterpretedValue))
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

functionSyntax :: EvaluatedFunction -> Maybe (CompiledTemplateResult InterpretedValue)
functionSyntax fn = case functionKind fn of
  DeclarationTemplateCallable syntax _ _ _ _ -> syntax
  CallableFunction syntax _ _ _ _ _ _ _ -> syntax
  FunctionSignature {} -> Nothing
  PrimitiveFunctionBody {} -> Nothing

functionPrepare
  :: EvaluatedFunction
  -> Maybe (InterpretedValue -> Either CallPreparationFailure PreparedFunctionArgument)
functionPrepare fn = case functionKind fn of
  FunctionSignature _ prepare _ -> Just prepare
  DeclarationTemplateCallable _ prepare _ _ _ -> prepare
  CallableFunction _ prepare _ _ _ _ _ _ -> prepare
  PrimitiveFunctionBody {} -> Nothing

functionIsValue :: EvaluatedFunction -> Bool
functionIsValue fn = case functionKind fn of
  CallableFunction {} -> True
  PrimitiveFunctionBody {} -> True
  _ -> False

functionInvoker :: EvaluatedFunction -> Maybe FunctionInvoker
functionInvoker fn = case functionKind fn of
  FunctionSignature {} -> Nothing
  DeclarationTemplateCallable _ _ _ inv _ -> Just inv
  CallableFunction _ _ _ _ inv _ _ _ -> Just inv
  PrimitiveFunctionBody _ inv _ -> Just inv

functionValidatesResult :: EvaluatedFunction -> Bool
functionValidatesResult fn = case functionKind fn of
  CallableFunction _ _ _ _ _ EnforceStaticCodomain _ _ -> True
  _ -> False

functionBodyIdentity :: EvaluatedFunction -> Maybe FunctionBodyIdentity
functionBodyIdentity fn = case functionKind fn of
  CallableFunction _ _ bodyId _ _ _ _ _ -> Just bodyId
  PrimitiveFunctionBody bodyId _ _ -> Just bodyId
  _ -> Nothing

functionClosedBlock :: EvaluatedFunction -> Maybe (Expression, ExpressionBlock)
functionClosedBlock fn = functionBodyIdentity fn >>= functionBodyClosedBlock

functionHasEqualityEvidence :: EvaluatedFunction -> Bool
functionHasEqualityEvidence fn = case functionKind fn of
  FunctionSignature {} -> True
  DeclarationTemplateCallable _ _ (Just _) _ _ -> True
  DeclarationTemplateCallable _ _ Nothing _ _ -> False
  CallableFunction _ _ bodyId _ _ _ _ _ -> functionBodyHasEqualityEvidence bodyId
  PrimitiveFunctionBody bodyId _ _ -> functionBodyHasEqualityEvidence bodyId

functionSignatureAttach
  :: EvaluatedFunction
  -> Maybe (EvaluatedExpressionBlock -> Either InterpretingError InterpretedValue)
functionSignatureAttach fn = case functionKind fn of
  FunctionSignature _ _ attach -> attach
  _ -> Nothing

functionInverse
  :: EvaluatedFunction
  -> Maybe (Either InterpretingError FunctionInverseProof)
functionInverse fn = case functionKind fn of
  FunctionSignature {} -> Nothing
  DeclarationTemplateCallable _ _ _ _ inv -> inv
  CallableFunction _ _ _ _ _ _ _ inv -> inv
  PrimitiveFunctionBody _ _ inv -> inv

functionExistentialView :: EvaluatedFunction -> Maybe ExistentialPackageView
functionExistentialView fn = case functionKind fn of
  CallableFunction _ _ _ _ _ _ existential _ -> existential
  _ -> Nothing

-- | Role-specific smart constructors for opaque 'EvaluatedFunction' values.
makeFunctionSignatureValue
  :: InterpretedValue
  -> InterpretedValue
  -> (InterpretedValue -> Either CallPreparationFailure PreparedFunctionArgument)
  -> Expression
  -> Maybe (EvaluatedExpressionBlock -> Either InterpretingError InterpretedValue)
  -> InterpretedValue
makeFunctionSignatureValue domain codomain prepare written attachBlock =
  makeFunctionValue (EvaluatedFunction domain codomain
    (FunctionSignature written prepare attachBlock))

makeCallableFunctionValue
  :: InterpretedValue
  -> InterpretedValue
  -> Maybe (InterpretedValue -> Either CallPreparationFailure PreparedFunctionArgument)
  -> FunctionBodyIdentity
  -> [ScopedDependentDeclaration]
  -> FunctionInvoker
  -> CodomainValidation
  -> Maybe ExistentialPackageView
  -> Maybe (Either InterpretingError FunctionInverseProof)
  -> InterpretedValue
makeCallableFunctionValue domain codomain prepare bodyId inputs invoke validation existential inv =
  makeFunctionValue (EvaluatedFunction domain codomain
    (CallableFunction Nothing prepare bodyId inputs invoke validation existential inv))

makeTemplateCallableValue
  :: InterpretedValue
  -> InterpretedValue
  -> Maybe (CompiledTemplateResult InterpretedValue)
  -> Maybe (InterpretedValue -> Either CallPreparationFailure PreparedFunctionArgument)
  -> Maybe Expression
  -> FunctionInvoker
  -> Maybe (Either InterpretingError FunctionInverseProof)
  -> InterpretedValue
makeTemplateCallableValue domain codomain syntax prepare written invoke inv =
  makeFunctionValue (EvaluatedFunction domain codomain
    (DeclarationTemplateCallable syntax prepare written invoke inv))

-- | Attach a primitive function body to a function signature without exposing
-- raw 'EvaluatedFunction' or 'FunctionKind' constructors outside 'DatraTypes'.
attachPrimitiveBodyToSignature
  :: EvaluatedFunction
  -> InterpretedValue
  -> Maybe InterpretedValue
attachPrimitiveBodyToSignature sig bodyValue = do
  FunctionSignature _ sigPrepare Nothing <- pure (functionKind sig)
  body <- interpretedFunctionBody bodyValue
  PrimitiveFunctionBody bodyId bodyInvoke bodyInverse <- pure (functionKind body)
  pure $ makeFunctionValue EvaluatedFunction
    { functionDomain = functionDomain sig
    , functionCodomain = functionCodomain sig
    , functionKind = CallableFunction
        Nothing
        (Just sigPrepare)
        bodyId
        []
        bodyInvoke
        EnforceStaticCodomain
        Nothing
        bodyInverse
    }

interpretedFunctionBodyValue :: InterpretedValue -> Maybe InterpretedValue
interpretedFunctionBodyValue = fmap makeFunctionValue . interpretedFunctionBody

functionSyntaxEquivalent
  :: CompiledTemplateResult InterpretedValue
  -> CompiledTemplateResult InterpretedValue
  -> Bool
functionSyntaxEquivalent left right =
  maybe False (all (uncurry equivalentSegment))
    (zipExact (compiledTemplateResultSegments left) (compiledTemplateResultSegments right))
  where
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
  -> Maybe (Either NonEmptyStringLang Expression, [DeclarationModifier], ValueSemantics)
evaluatedInputSemantics scoped = case scopedDeclarationBinding scoped of
  EvaluatedDeclarationBinding headExpr mods (InterpretedDependentDeclarationValue value) ->
    Just (Right headExpr, blockModifiersToList mods, interpretedSemantics value)
  BoundParameterBinding _ binder value ->
    Just (Left (binderNameLanguage binder), [], interpretedSemantics value)
  _ -> Nothing

makeFunctionValue :: EvaluatedFunction -> InterpretedValue
makeFunctionValue function = result
  where
    inhabitation
      | isJust (functionExistentialView function) = UnknownInhabitation
      | functionIsValue function = UniqueInhabitant result
      | otherwise = UnknownInhabitation
    result =
      makeOpaqueFederationValue
        (FunctionForm function)
        inhabitation
        (FunctionSemantics (interpretedSemantics (functionDomain function))
          (interpretedSemantics (functionCodomain function))
          semanticsIdentity
          (traverse evaluatedInputSemantics closedInputs))
    (semanticsIdentity, closedInputs) = case functionKind function of
      FunctionSignature written _ _ ->
        (Left (normalizeExpression written), [])
      DeclarationTemplateCallable _ _ (Just written) _ _ ->
        (Left (normalizeExpression written), [])
      DeclarationTemplateCallable _ _ Nothing _ _ ->
        (Right opaqueFunctionBodyIdentity, [])
      CallableFunction _ _ bodyId inputs _ _ _ _ ->
        (Right bodyId, inputs)
      PrimitiveFunctionBody bodyId _ _ ->
        (Right bodyId, [])

-- | Refine a function value against a compatible target signature. Existential,
-- coalized-map, declaration-family, and inverse views stay lazy and are
-- preserved only when the refined domain and codomain contracts remain equivalent.
refineFunctionValue
  :: InterpretedValue
  -> EvaluatedFunction
  -> EvaluatedFunction
  -> (InterpretedValue -> Either CallPreparationFailure PreparedFunctionArgument)
  -> InterpretedValue
refineFunctionValue source original signature refinedPrepare =
  modifyAnnotations
    (\anns -> anns
      { annotationScopeProtection = interpretedScopeProtection source
      , annotationCoalizedView =
          if equivalent
            then annotationCoalizedView (interpretedAnnotations source)
            else NoCoalizedView
      , annotationDeclarationFamily =
          if equivalent
            then annotationDeclarationFamily (interpretedAnnotations source)
            else Nothing
      })
    (makeFunctionValue EvaluatedFunction
      { functionDomain = functionDomain signature
      , functionCodomain = functionCodomain signature
      , functionKind = refinedKind
      })
  where
    equivalent =
      valuesProveEqual (functionDomain original) (functionDomain signature)
        && valuesProveEqual (functionCodomain original) (functionCodomain signature)
    retainedExistential
      | equivalent = functionExistentialView original
      | otherwise = Nothing
    retainedInverse
      | equivalent = functionInverse original
      | otherwise = Nothing
    refinedKind = case functionKind original of
      CallableFunction syntax _ bodyId inputs invoker _ _ _ ->
        CallableFunction syntax (Just refinedPrepare) bodyId inputs invoker
          EnforceStaticCodomain retainedExistential retainedInverse
      PrimitiveFunctionBody bodyId invoker _ ->
        CallableFunction Nothing (Just refinedPrepare) bodyId [] invoker
          EnforceStaticCodomain Nothing retainedInverse
      DeclarationTemplateCallable syntax _ written invoker _ ->
        DeclarationTemplateCallable syntax (Just refinedPrepare) written invoker retainedInverse
      FunctionSignature _ _ _ -> case functionKind signature of
        FunctionSignature sigExpr _ _ -> FunctionSignature sigExpr refinedPrepare Nothing
        other -> other

-- | Add a declaration's callable syntax without rebuilding the function.
-- Reconstructing through 'makeFunctionValue' would discard auxiliary runtime
-- capabilities such as derived views and specification evidence.
withFunctionSyntax
  :: CompiledTemplateResult InterpretedValue
  -> InterpretedValue
  -> InterpretedValue
withFunctionSyntax evaluated =
  updateFunctionForm $ \function -> function
    { functionKind = case functionKind function of
        DeclarationTemplateCallable _ prepare written inv invProof ->
          DeclarationTemplateCallable (Just evaluated) prepare written inv invProof
        CallableFunction _ prepare bodyId inputs inv validation views invProof ->
          CallableFunction (Just evaluated) prepare bodyId inputs inv validation views invProof
        other -> other
    }

makePrimitiveFunctionBody
  :: PrimitiveFunctionBodyKind
  -> Maybe (Either InterpretingError FunctionInverseProof)
  -> (InterpretedValue -> Either InterpretingError InterpretedValue)
  -> InterpretedValue
makePrimitiveFunctionBody kind inverseProof body =
  buildValue
    (FunctionForm implementation)
    (TotalMapCarrier NoInsertion emptyInterpretedMap IndeterminateInterpretedMapLength Nothing)
    (FunctionBodySemantics kind)
  where
    implementation = EvaluatedFunction
      { functionDomain = anyTypeValue
      , functionCodomain = anyTypeValue
      , functionKind = PrimitiveFunctionBody
          (makePrimitiveFunctionBodyIdentity kind)
          (\_ _ prepared -> do
            value <- body (functionPreparedArgument prepared)
            pure (EvaluatedFunctionInvocation value Nothing))
          inverseProof
      }

interpretedFunctionBody :: InterpretedValue -> Maybe EvaluatedFunction
interpretedFunctionBody value = case valueSourceForm value of
  FunctionForm function
    | PrimitiveFunctionBody {} <- functionKind function -> Just function
  DependentDeclarationValueForm decl ->
    interpretedFunctionBody (declarationEffectivePayload decl)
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

makeExpressionBlockClosure
  :: ExpressionBlock
  -> [ScopedDependentDeclaration]
  -> [OpenedDeclarationProvider]
  -> EvaluatedExpressionBlockClosure
makeExpressionBlockClosure = EvaluatedExpressionBlockClosure

-- | Whether a block's declarations and result expression share one lexical
-- home or come from distinct scopes (e.g. a syntax macro combining module
-- declarations with a caller's result expression).
data BlockScopes scope
  = SharedBlockScope !scope
  | SplitBlockScopes !scope !scope
  deriving (Eq, Show, Functor, Foldable, Traversable)

blockDeclarationsScope :: BlockScopes scope -> scope
blockDeclarationsScope (SharedBlockScope scope) = scope
blockDeclarationsScope (SplitBlockScopes declarationsScope _) = declarationsScope

blockResultScope :: BlockScopes scope -> scope
blockResultScope (SharedBlockScope scope) = scope
blockResultScope (SplitBlockScopes _ resultScope) = resultScope

-- | Live lexical origin of a @do ... yield ...@ block. Retained so that
-- execution and function-body attachment preserve exact declaration
-- occurrences, nested scope layers, and lazy capture-schema evaluation without
-- eagerly forcing structural closure collection.
data EvaluatedExpressionBlockOrigin = EvaluatedExpressionBlockOrigin
  { blockOriginScopes :: !(BlockScopes Scope)
  , blockOriginDeclarations :: [BlockEntry Expression]
  , blockOriginResult :: Expression
  }

makeExpressionBlockOrigin
  :: BlockScopes Scope
  -> [BlockEntry Expression]
  -> Expression
  -> EvaluatedExpressionBlockOrigin
makeExpressionBlockOrigin = EvaluatedExpressionBlockOrigin

-- | Opaque sum representation of an expression block: either a live block
-- retaining its defining scopes (plus an optional lazy structural closure for
-- equality) or a detached closed block for replay across serialization.
-- An unbacked block with neither origin nor closure is unrepresentable.
data EvaluatedExpressionBlock
  = LiveExpressionBlock
      !EvaluatedExpressionBlockOrigin
      (Maybe EvaluatedExpressionBlockClosure)
  | ClosedExpressionBlock !EvaluatedExpressionBlockClosure

makeLiveExpressionBlock
  :: EvaluatedExpressionBlockOrigin
  -> Maybe EvaluatedExpressionBlockClosure
  -> EvaluatedExpressionBlock
makeLiveExpressionBlock = LiveExpressionBlock

makeClosedExpressionBlock
  :: ExpressionBlock
  -> [ScopedDependentDeclaration]
  -> [OpenedDeclarationProvider]
  -> EvaluatedExpressionBlock
makeClosedExpressionBlock source inputs providers =
  ClosedExpressionBlock (EvaluatedExpressionBlockClosure source inputs providers)

foldEvaluatedExpressionBlock
  :: (EvaluatedExpressionBlockOrigin -> a)
  -> (EvaluatedExpressionBlockClosure -> a)
  -> EvaluatedExpressionBlock
  -> a
foldEvaluatedExpressionBlock onLive onClosed block = case block of
  LiveExpressionBlock origin _ -> onLive origin
  ClosedExpressionBlock closure -> onClosed closure

evaluatedExpressionBlockClosure
  :: EvaluatedExpressionBlock
  -> Maybe EvaluatedExpressionBlockClosure
evaluatedExpressionBlockClosure block = case block of
  LiveExpressionBlock _ closure -> closure
  ClosedExpressionBlock closure -> Just closure

evaluatedExpressionBlockSource :: EvaluatedExpressionBlock -> Maybe ExpressionBlock
evaluatedExpressionBlockSource =
  fmap blockClosureSource . evaluatedExpressionBlockClosure

evaluatedExpressionBlockInputs :: EvaluatedExpressionBlock -> [ScopedDependentDeclaration]
evaluatedExpressionBlockInputs =
  maybe [] blockClosureInputs . evaluatedExpressionBlockClosure

evaluatedExpressionBlockProviders :: EvaluatedExpressionBlock -> [OpenedDeclarationProvider]
evaluatedExpressionBlockProviders =
  maybe [] blockClosureProviders . evaluatedExpressionBlockClosure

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

data OrderedViewSpec
  = NoOrderedView
  | MapOrderedView
  | ExplicitOrderedView (OrdinalSequence (Either InterpretingError InterpretedValue))

resolveOrderedView
  :: InterpretedMap
  -> OrderedViewSpec
  -> Maybe (OrdinalSequence (Either InterpretingError InterpretedValue))
resolveOrderedView valueMap orderedSpec = case orderedSpec of
  NoOrderedView -> Nothing
  MapOrderedView -> Just (mapOrderedSequence valueMap)
  ExplicitOrderedView seqView -> Just seqView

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

makeSpecifiedValue
  :: ValueSpecification
  -> ValueForm
  -> InterpretedMap
  -> InterpretedAtlasMapFederation
  -> ValueSemantics
  -> InterpretedValue
makeSpecifiedValue spec form valueMap federation semantics = result
  where
    inhabitation = case spec of
      DirectSpecification _ -> UniqueInhabitant result
      FederationSpecification source _ _ -> interpretedValueInhabitation source
    result = InterpretedValue
      { interpretedStoredForm = form
      , interpretedCarrier = FederationMapCarrier
          NoInsertion valueMap federation inhabitation DefinedInterpretedMapLength Nothing
      , interpretedSemantics = semantics
      , interpretedStructuralPublicContract = specificationPublicContract spec
      , interpretedAnnotations = emptyValueAnnotations
          { annotationSpecification = Just spec }
      }

makeEvaluatedExpressionBlockValue :: EvaluatedExpressionBlock -> InterpretedValue
makeEvaluatedExpressionBlockValue block = makeOpaqueSingletonValue
  (ExpressionBlockForm block)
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
expressionBlockTypeValue = makeOpenTypeValue
  ExpressionBlockTypeForm
  ExpressionBlockTypeSemantics

interpretedExpressionBlock :: InterpretedValue -> Maybe EvaluatedExpressionBlock
interpretedExpressionBlock value = case valueSourceForm value of
  ExpressionBlockForm block -> Just block
  DependentDeclarationValueForm decl ->
    interpretedExpressionBlock (declarationEffectivePayload decl)
  _ -> Nothing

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

makeDependentDeclarationBranchValue
  :: EvaluatedDependentDeclarationBranch
  -> InterpretedValue
makeDependentDeclarationBranchValue branch =
  case evaluatedDependentDeclarationBranchImplementation branch of
    InterpretedDependentDeclarationValue value ->
      modifyAnnotations
        (\anns -> anns
          { annotationDeclarationApplication = Just (ApplyInterpretedDeclarationBranch value) })
        value
    NativeDependentDeclarationHook hook ->
      modifyAnnotations
        (\anns -> anns
          { annotationDeclarationApplication = Just
              (InvokeNativeDeclarationBranch
                (evaluatedDependentDeclarationBranchCaptures branch)
                hook) })
        (makeOpenTypeValue
          (MapForm DecisionRefuted)
          (nativeDependentDeclarationBranchSemantics hook branch))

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
interpretedFunction value = case exactValueForm value of
  Just (FunctionForm function) -> Just function
  _ -> Nothing

functionAlternatives :: InterpretedValue -> [EvaluatedFunction]
functionAlternatives value = case valueSourceForm value of
  EitherForm alternatives ->
    functionAlternatives (evaluatedEitherLeft alternatives)
      <> functionAlternatives (evaluatedEitherRight alternatives)
  DependentDeclarationValueForm decl ->
    functionAlternatives (declarationEffectivePayload decl)
  FunctionForm function -> [function]
  _ -> []

-- | True only when every branch of the value is callable.  Merely finding a
-- function somewhere inside an Either is not enough: mixed federations still
-- use ordinary structural specification and subfederation rules.
isFunctionFamily :: InterpretedValue -> Bool
isFunctionFamily value = case valueSourceForm value of
  EitherForm alternatives ->
    isFunctionFamily (evaluatedEitherLeft alternatives)
      && isFunctionFamily (evaluatedEitherRight alternatives)
  DependentDeclarationValueForm decl ->
    isFunctionFamily (declarationEffectivePayload decl)
  FunctionForm _ -> True
  _ -> False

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

data ValueForm
  = NeverForm
  | PrimitiveTypeForm PrimitiveType
  | FunctionForm EvaluatedFunction
  | ExpressionBlockForm EvaluatedExpressionBlock
  | ExpressionBlockTypeForm
  | DeclarationExpressionForm (DependentDeclaration Expression)
  | DeclarationExpressionTypeForm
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

-- | Source presentation is an explicit capability, independent of semantic
-- identity. A value can be presented either by the simple identifier supplied
-- by a non-@rule@ declaration or by normalized Datra syntax. Values without
-- either capability are not renderable.
data ValuePresentation
  = DeclarationPresentation SimpleIdentifierString
  | IntegerPresentation !Integer
  | NegatedPresentation !ValuePresentation
  | FunctionTypePresentation !ValuePresentation !ValuePresentation
  | ASTPresentation Expression
  deriving (Eq, Show)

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

preparedDependentSlotName :: PreparedDependentSlot -> Maybe BinderName
preparedDependentSlotName = slotBindingName . preparedDependentSlotBinding

preparedDependentSlotOptional :: PreparedDependentSlot -> Bool
preparedDependentSlotOptional = slotBindingIsOptional . preparedDependentSlotBinding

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
  { sourceWitnessBranchOrdinal :: !BranchIndex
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
  | otherwise = case zipExact (sourceWitnessValues left) (sourceWitnessValues right) of
      Nothing -> DecisionRefuted
      Just pairs -> mapDecision (const ()) (decideAll (map (uncurry decideValueEquality) pairs))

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

clearDeclarationCanonicalEvidence :: DeclarationNameEvidence -> DeclarationNameEvidence
clearDeclarationCanonicalEvidence evidence =
  evidence { declarationCanonicalEvidence = Nothing }

data EvaluatedDependentDeclarationImplementation
  = InterpretedDependentDeclarationValue InterpretedValue
  | NativeDependentDeclarationHook NativeDeclarationHook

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
  , scopeNextDeclarationSlot :: SlotIndex DeclarationOccurrenceTag
  , scopeHandoff :: Maybe ScopeHandoff
  }

data ScopeHandoff = ScopeHandoff
  { scopeHandoffReceiver :: ScopeActivation
  , scopeHandoffPolicyDecision
      :: ScopeProtectionPolicy -> ScopeHandoffDecision
  }

-- | Whether a contextual binding targets the private indexed accessor
-- (@_this@/@_it@) or the depth-0 surface alias (@this@/@it@).
data ContextualTarget
  = ContextualPrivate
  | ContextualSurface
  deriving (Eq, Ord, Enum, Bounded, Show)

-- | One frame in a contextual chain, separating the lazy contextual value
-- thunk from optional static 'DeclarationGroup' provider metadata (populated
-- for block @this@, @Nothing@ for value/@Fun@ contextuals) so closure analysis
-- can inspect static providers without forcing value thunks.
data ContextualEntry = ContextualEntry
  { contextualEntryValue :: Either InterpretingError InterpretedValue
  , contextualEntryProvider :: !(Maybe DeclarationGroup)
  }

-- | Non-empty enclosing chain of contextual entries (head = depth 0).
type ContextualChain = NonEmpty ContextualEntry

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

data DeclarationOccurrenceTag

-- | A slot allocated in the owner's lexical activation.
data DeclarationOccurrence =
  DeclarationOccurrence DynamicScopeLabel (SlotIndex DeclarationOccurrenceTag)
  deriving (Eq, Ord)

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
      :: String -> Either InterpretingError (Maybe LazyMember)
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

-- | Single opaque namespace authority on 'InterpretedValue', separating lexical
-- declaration groups, O(|k|)-guarded named member lookup, and optional
-- ordinal enumeration.
data DependentDeclarationFamily = DependentDeclarationFamily
  { dependentDeclarationFamilyDeclarations :: Maybe DeclarationGroup
  , dependentDeclarationFamilyNamespace :: NamedNamespace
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
  , annotationDeclarationFamily :: !(Maybe DependentDeclarationFamily)
  , annotationCoalizedView :: !CoalizedViewState
  , annotationDeclarationApplication :: !(Maybe DependentDeclarationBranchApplication)
  , annotationIntegerRangeDescription :: !(Maybe IntegerRangeDescription)
  }

emptyValueAnnotations :: ValueAnnotations
emptyValueAnnotations = ValueAnnotations
  { annotationSpecification = Nothing
  , annotationCanonicalWitness = Nothing
  , annotationScopeProtection = Nothing
  , annotationSpecificationTarget = Nothing
  , annotationDeclarationFamily = Nothing
  , annotationCoalizedView = NoCoalizedView
  , annotationDeclarationApplication = Nothing
  , annotationIntegerRangeDescription = Nothing
  }

data InterpretedValue = InterpretedValue
  { interpretedStoredForm :: !ValueForm
  , interpretedCarrier :: !ValueCarrier
  , interpretedSemantics :: !ValueSemantics
  , interpretedStructuralPublicContract :: Decision ()
  , interpretedAnnotations :: !ValueAnnotations
  }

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

updateFunctionForm
  :: (EvaluatedFunction -> EvaluatedFunction)
  -> InterpretedValue
  -> InterpretedValue
updateFunctionForm update value = case exactValueForm value of
  Just (FunctionForm function) ->
    updateValueForm (FunctionForm (update function)) value
  _ -> value

interpretedSpecification :: InterpretedValue -> Maybe ValueSpecification
interpretedSpecification = annotationSpecification . interpretedAnnotations

interpretedCanonicalValueWitness :: InterpretedValue -> Maybe DeclarationCanonicalWitness
interpretedCanonicalValueWitness = annotationCanonicalWitness . interpretedAnnotations

interpretedScopeProtection :: InterpretedValue -> Maybe ScopeProtection
interpretedScopeProtection = annotationScopeProtection . interpretedAnnotations

interpretedSpecificationTargetEvidence :: InterpretedValue -> Maybe InterpretedValue
interpretedSpecificationTargetEvidence = annotationSpecificationTarget . interpretedAnnotations

externalCoalizedOrdinalValue :: InterpretedValue -> Maybe InterpretedValue
externalCoalizedOrdinalValue value = case annotationCoalizedView (interpretedAnnotations value) of
  ExternalCoalizedView (Right (Just coalized)) -> Just (coalizedMapOrdinalValue coalized)
  _ -> Nothing

interpretedDependentDeclarationFamily :: InterpretedValue -> Maybe DependentDeclarationFamily
interpretedDependentDeclarationFamily value =
  annotationDeclarationFamily (interpretedAnnotations value)
    <|> (externalCoalizedOrdinalValue value >>= interpretedDependentDeclarationFamily)

interpretedCoalizedMapViewChecked
  :: InterpretedValue
  -> Either InterpretingError (Maybe CoalizedMapView)
interpretedCoalizedMapViewChecked value =
  case annotationCoalizedView (interpretedAnnotations value) of
    NoCoalizedView -> Right Nothing
    SelfCoalizedEnumeration enumeration -> Right (Just (CoalizedMapView value enumeration))
    ExternalCoalizedView attempt -> attempt

interpretedCoalizedMapView :: InterpretedValue -> Maybe CoalizedMapView
interpretedCoalizedMapView = either (const Nothing) id . interpretedCoalizedMapViewChecked

effectiveCarrier :: InterpretedValue -> ValueCarrier
effectiveCarrier value =
  maybe (interpretedCarrier value) interpretedCarrier (externalCoalizedOrdinalValue value)

interpretedDependentDeclarationApplication
  :: InterpretedValue
  -> Maybe DependentDeclarationBranchApplication
interpretedDependentDeclarationApplication =
  annotationDeclarationApplication . interpretedAnnotations

interpretedIntegerRangeDescription :: InterpretedValue -> Maybe IntegerRangeDescription
interpretedIntegerRangeDescription =
  annotationIntegerRangeDescription . interpretedAnnotations

interpretedFunctionInverse
  :: InterpretedValue
  -> Maybe (Either InterpretingError FunctionInverseProof)
interpretedFunctionInverse value =
  interpretedFunction value >>= functionInverse

interpretedTypeFamily :: InterpretedValue -> DatraTypeFamily
interpretedTypeFamily value
  | isJust (interpretedSpecification value) = StructuralTypeFamily
  | otherwise = case interpretedStoredForm value of
      PrimitiveTypeForm kind -> PrimitiveTypeFamily kind
      FunctionForm fn
        | PrimitiveFunctionBody {} <- functionKind fn ->
            PrimitiveTypeFamily PrimitiveFunctionBodyPrimitive
        | otherwise -> FunctionTypeFamily
      ExpressionBlockForm _ -> ExpressionBlockTypeFamily
      ExpressionBlockTypeForm -> ExpressionBlockTypeFamily
      DeclarationExpressionForm _ -> DeclarationExpressionTypeFamily
      DeclarationExpressionTypeForm -> DeclarationExpressionTypeFamily
      CoalizationForm operand -> interpretedTypeFamily operand
      SkipForm payload -> interpretedTypeFamily payload
      _ -> StructuralTypeFamily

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

interpretedLengthable :: InterpretedValue -> Maybe Lengthable
interpretedLengthable value = case effectiveCarrier value of
  NonMapCarrier _ -> Nothing
  TotalMapCarrier _ valueMap DefinedInterpretedMapLength _ ->
    Just (Lengthable (interpretedMapFinalOrderType valueMap))
  TotalMapCarrier _ _ IndeterminateInterpretedMapLength _ -> Nothing
  FederationMapCarrier _ valueMap _ _ DefinedInterpretedMapLength _ ->
    Just (Lengthable (interpretedMapFinalOrderType valueMap))
  FederationMapCarrier _ _ _ _ IndeterminateInterpretedMapLength _ -> Nothing

mapOrderedSequence
  :: InterpretedMap
  -> OrdinalSequence (Either InterpretingError InterpretedValue)
mapOrderedSequence valueMap =
  OrdinalSequence (interpretedMapFinalOrderType valueMap)
    (sequence . interpretedMapValueAtChecked valueMap)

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

-- | Evidence that a value's final Atlas page has a semantically meaningful
-- order type. This is distinct from map totality: lazy maps have a known
-- length, while function and template placeholder maps do not.
newtype Lengthable = Lengthable
  { lengthableOrderType :: Ordinal }

data InterpretedValueLength
  = DefinedInterpretedMapLength
  | IndeterminateInterpretedMapLength

-- | Structural invariant: open type forms and empty forms can never denote a
-- single total atlas map, preventing accidental singleton classification.
formAllowsTotalMap :: ValueForm -> Bool
formAllowsTotalMap form = case form of
  NeverForm -> False
  PrimitiveTypeForm _ -> False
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
  | isJust (interpretedDependentDeclarationApplication value) = DecisionRefuted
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
  ExpressionBlockForm _ -> DecisionRefuted
  ExpressionBlockTypeForm -> DecisionRefuted
  DeclarationExpressionForm _ -> DecisionRefuted
  DeclarationExpressionTypeForm -> DecisionRefuted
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

mapEitherAlternatives
  :: (InterpretedValue -> InterpretedValue)
  -> InterpretedValue
  -> Maybe InterpretedValue
mapEitherAlternatives operation value =
  case exactValueForm value of
    Just (EitherForm alternatives) ->
      let left' = operation (evaluatedEitherLeft alternatives)
          right' = operation (evaluatedEitherRight alternatives)
          form' = EitherForm alternatives
            { evaluatedEitherLeft = left'
            , evaluatedEitherRight = right'
            }
      in Just (updateValueForm form' value)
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
withDependentDeclarationFamily family =
  modifyAnnotations (\anns -> anns { annotationDeclarationFamily = Just family })

interpretedStringTemplate
  :: InterpretedValue
  -> Maybe (CompiledStringTemplate InterpretedValue)
interpretedStringTemplate value = case exactValueForm value of
  Just (StringTemplateForm template) -> Just template
  _ -> Nothing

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

protectInterpretedValue
  :: DynamicScopeLabel
  -> NonEmpty ScopeProtectionPolicy
  -> InterpretedValue
  -> InterpretedValue
protectInterpretedValue label policies =
  modifyAnnotations (\anns -> anns
    { annotationScopeProtection = Just
        (ScopeProtection label (normalizePolicies policies))
    })
  where
    normalizePolicies (first NonEmpty.:| remaining) =
      first NonEmpty.:| foldr add [] remaining
      where
        add policy accumulated
          | policy == first || policy `elem` accumulated = accumulated
          | otherwise = policy : accumulated

inheritScopeProtection :: InterpretedValue -> InterpretedValue -> InterpretedValue
inheritScopeProtection fallback value =
  modifyAnnotations
    (\anns -> anns
      { annotationScopeProtection =
          annotationScopeProtection anns <|> interpretedScopeProtection fallback
      })
    value

withoutScopeProtection :: InterpretedValue -> InterpretedValue
withoutScopeProtection =
  modifyAnnotations (\anns -> anns { annotationScopeProtection = Nothing })

-- | Whether an evaluated value denotes the canonical empty map / empty string (@()@ / @""@).
isEmptyMap :: InterpretedValue -> Bool
isEmptyMap value =
  interpretedValueHasTotalMap value
    && isEmptyPages (interpretedMapPageCount (interpretedMap value))
    && interpretedSemanticResult value == CanonicalMap emptyAtlasPages []

makeDependentSumCollectionValue
  :: CollectionDependentSumKind
  -> ValueSemantics
  -> InterpretedValue
  -> (InterpretedValue -> Either InterpretingError InterpretedValue)
  -> (InterpretedValue -> Either InterpretingError InterpretedValue)
  -> InterpretedValue
makeDependentSumCollectionValue kind semantics staticTarget specify access =
  makeFederationMapValue
    (DependentSumForm (CollectionDependentSum staticTarget specify access kind))
    (interpretedInsertionCapability staticTarget)
    (interpretedMap staticTarget)
    (interpretedAtlasMapFederation staticTarget)
    UnknownInhabitation
    IndeterminateInterpretedMapLength
    NoOrderedView
    semantics

makeListDependentSumValue
  :: InterpretedValue
  -> InterpretedValue
  -> (InterpretedValue -> Either InterpretingError InterpretedValue)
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
  -> (InterpretedValue -> Either InterpretingError InterpretedValue)
  -> InterpretedValue
makeStreamDependentSumValue elementType =
  makeDependentSumCollectionValue
    (StreamDependentSum elementType)
    (StreamSemantics (interpretedSemantics elementType))

-- | Construct an existential package validation view for a generic function
-- value. 'reservationTarget' is retained lazily without forcing the body.
makeExistentialPackageView
  :: InterpretedValue
  -> (InterpretedValue -> Either InterpretingError InterpretedValue)
  -> Maybe InterpretedValue
  -> ExistentialPackageView
makeExistentialPackageView = ExistentialPackageView

collectionDependentSumView :: InterpretedValue -> Maybe CollectionDependentSum
collectionDependentSumView value =
  case exactValueForm value of
    Just (DependentSumForm dependent) -> Just dependent
    _ -> Nothing

dependentSumView :: InterpretedValue -> Maybe DependentSumView
dependentSumView value =
  case exactValueForm value of
    Just (DependentSumForm dependent) -> Just (CollectionSumView dependent)
    Just (FunctionForm function) -> ExistentialSumView <$> functionExistentialView function
    _ -> Nothing

dependentSumElementType :: InterpretedValue -> Maybe InterpretedValue
dependentSumElementType value =
  case interpretedSpecificationTargetEvidence value
      >>= dependentSumElementType of
    Just elementType -> Just elementType
    Nothing ->
      case collectionKind <$> collectionDependentSumView value of
        Just (ListDependentSum elementType) -> Just elementType
        Just (StreamDependentSum elementType) -> Just elementType
        Nothing -> case valueView value of
          SpecifiedValue (FederationSpecification _ _ branches) _ ->
            commonElementTypes (map dependentSumElementType branches)
          SpecifiedValue spec _ ->
            dependentSumElementType (valueSpecificationTarget spec)
          ExactValue (EitherForm alternatives) -> commonElementType
            (dependentSumElementType (evaluatedEitherLeft alternatives))
            (dependentSumElementType (evaluatedEitherRight alternatives))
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
    Nothing -> case exactValueForm value of
      Just (EitherForm alternatives) ->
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
withSpecificationTargetEvidence target =
  modifyAnnotations (\anns -> anns { annotationSpecificationTarget = Just target })

-- | The semantic, ordinal-indexed view of a genuinely ordered Atlas map.
-- This is separate from 'interpretedMap': every runtime value has an erased
-- map presentation, but not every value denotes an ordered family whose
-- positions may be used as generic witnesses.
orderedAtlasMapView
  :: InterpretedValue
  -> Maybe (OrdinalSequence (Either InterpretingError InterpretedValue))
orderedAtlasMapView value = case effectiveCarrier value of
  NonMapCarrier _ -> Nothing
  TotalMapCarrier _ _ _ view -> view
  FederationMapCarrier _ _ _ _ _ view -> view

-- | The single lazy map capability shared by product and sum generics.  The
-- ordinal carrier is authoritative for access and concatenation; enumeration is
-- only its fair countable traversal, so it can never drift onto another family.
data CoalizedMapView = CoalizedMapView
  { coalizedMapOrdinalValue :: InterpretedValue
  , coalizedMapEnumeration :: OrdinalEnumeration
  }

makeCoalizedMapView :: InterpretedValue -> CoalizedMapView
makeCoalizedMapView view = CoalizedMapView
  view
  (ordinalEnumeration (interpretedMapFinalOrderType (interpretedMap view)))

-- | Retain a value's primary behavior while exposing another value through
-- ordinary Atlas access.
withCoalizedMapView :: InterpretedValue -> InterpretedValue -> InterpretedValue
withCoalizedMapView view =
  modifyAnnotations (\anns -> anns
    { annotationCoalizedView = ExternalCoalizedView (Right (Just (makeCoalizedMapView view))) })

-- | Lazily attach a deferred coalized map view without forcing generic bounds
-- or function bodies at construction time.
withDeferredCoalizedMapView
  :: Either InterpretingError (Maybe InterpretedValue)
  -> InterpretedValue
  -> InterpretedValue
withDeferredCoalizedMapView attempt =
  modifyAnnotations (\anns -> anns
    { annotationCoalizedView = ExternalCoalizedView (fmap (fmap makeCoalizedMapView) attempt) })

-- | Mark a value with a fair ordinal enumeration of its own carrier without
-- creating a self-referential carrier overlay.
withSelfCoalizedEnumeration :: InterpretedValue -> InterpretedValue
withSelfCoalizedEnumeration value =
  modifyAnnotations (\anns -> anns
    { annotationCoalizedView = SelfCoalizedEnumeration
        (ordinalEnumeration (interpretedMapFinalOrderType (interpretedMap value))) })
    value

-- | Internal helper for 'Evaluation.Overload' transforming a projected
-- collection dependent sum's access projection. Not exported from 'DatraTypes'.
mapCollectionDependentSumAccess
  :: (InterpretedValue -> Either InterpretingError InterpretedValue)
  -> InterpretedValue
  -> InterpretedValue
mapCollectionDependentSumAccess access value =
  case exactValueForm value of
    Just (DependentSumForm dependent) ->
      updateValueForm (DependentSumForm (dependent { collectionAccess = access })) value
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
makeCheckedLazyMapValue orderType produce
  | isZeroOrdinal orderType =
      makeTotalAtlasMapValue
        (SequentialMapForm [])
        NoInsertion
        emptyInterpretedMap
        (MapSemantics emptyAtlasPages [])
  | otherwise =
      makeFederationMapValue
        (MapForm (lazyOrderContract orderType))
        NoInsertion
        valueMap
        (SingletonAtlasMapFederation valueMap)
        UnknownInhabitation
        DefinedInterpretedMapLength
        MapOrderedView
        (MapSemantics flatAtlasPages [])
  where
    values = OrdinalSequence orderType
      (either (const Nothing) id . valueAt)
    valueAt position
      | position `ordinalLT` orderType = produce position
      | otherwise = Right Nothing
    valueMap = InterpretedMap
        flatAtlasPages
        values
        valueAt
        []

interpretedTotalAtlasMap :: InterpretedValue -> Maybe InterpretedTotalAtlasMap
interpretedTotalAtlasMap value = case effectiveCarrier value of
  TotalMapCarrier _ valueMap _ _ -> Just (InterpretedTotalAtlasMap valueMap)
  _ -> Nothing

interpretedValueHasTotalMap :: InterpretedValue -> Bool
interpretedValueHasTotalMap = isJust . interpretedTotalAtlasMap

-- | Lazy federation-inhabitation witness derived from 'ValueCarrier'.
-- Existential functions carry 'UnknownInhabitation' directly without forcing
-- any deferred 'ExternalCoalizedView'; total Atlas maps are always uniquely
-- inhabited by themselves.
interpretedValueInhabitation :: InterpretedValue -> FederationInhabitation InterpretedValue
interpretedValueInhabitation value = case exactValueForm value of
  Just (FunctionForm fn)
    | isJust (functionExistentialView fn) -> UnknownInhabitation
  _ -> case effectiveCarrier value of
    NonMapCarrier inhabitation -> inhabitation
    TotalMapCarrier {} -> UniqueInhabitant value
    FederationMapCarrier _ _ _ inhabitation _ _ -> inhabitation

-- | Opaque read-only query returning the sole inhabitant of a uniquely
-- inhabited federation (a total Atlas map or degenerate singleton federation).
uniqueInhabitant :: InterpretedValue -> Maybe InterpretedValue
uniqueInhabitant = uniqueInhabitantFrom . interpretedValueInhabitation

-- | Single authority enforcing that @a : b@ type annotations cannot be
-- uniquely inhabited singletons (which must use @a := b@ instead).
requireNonSingletonTypeAnnotation :: InterpretedValue -> Either InterpretingError ()
requireNonSingletonTypeAnnotation value = case interpretedValueInhabitation value of
  UniqueInhabitant _ -> Left SingletonTypeAnnotation
  _ -> Right ()

interpretedCanonicalResult :: InterpretedValue -> CanonicalResult
interpretedCanonicalResult value =
  case coalizedMapResult value of
    Just result -> result
    Nothing -> canonicalResult (interpretedSemantics value)

-- | Canonical rendering is a consumer of a coalized map, not part of its
-- construction. It follows the same fair enumeration for every ordinal order:
-- finite enumerations terminate, while transfinite enumerations stay lazy and
-- productive. Functions retain their callable presentation until concatenation
-- produces a map value.
coalizedMapResult :: InterpretedValue -> Maybe CanonicalResult
coalizedMapResult value = do
  guard (isNothing (interpretedDependentDeclarationApplication value))
  guard (case exactValueForm value of
    Just (FunctionForm _) -> False
    _ -> True)
  coalized <- interpretedCoalizedMapView value
  let valueMap = interpretedMap (coalizedMapOrdinalValue coalized)
  pure (CanonicalMap
    (interpretedMapPageCount valueMap)
    (mapMaybe (fmap interpretedCanonicalResult . interpretedMapValueAt valueMap)
      (ordinalEnumerationPositions (coalizedMapEnumeration coalized))))

-- | Structural identity for type checks and semantic comparisons.
interpretedSemanticResult :: InterpretedValue -> CanonicalResult
interpretedSemanticResult = canonicalResult . interpretedSemantics

isNothingValue :: InterpretedValue -> Bool
isNothingValue value = case exactValueForm value of
  Just NothingForm -> True
  _ -> False

-- | Whether a value was proved to inhabit the @Nothing@ branch of a @Maybe@
-- federation (directly 'NothingForm', or specified into @Nothing@ / the
-- @Nothing@ branch of @Nothing | Just T@).
isSpecifiedNothing :: InterpretedValue -> Bool
isSpecifiedNothing value = case valueView value of
  ExactValue NothingForm -> True
  SpecifiedValue spec _ ->
    case exactValueForm (valueSpecificationTarget spec) of
      Just NothingForm -> True
      Just (EitherForm alts)
        | DirectSpecification direct <- spec
        , EvaluatedEitherMember DatraFalse _ <- evaluatedSpecificationMember direct
        , Just NothingForm <- exactValueForm (evaluatedEitherLeft alts)
        , Just _ <- justUnderlying (evaluatedEitherRight alts) -> True
      _ -> False
  _ -> False

-- | Construct the @Just@ branch of a @Maybe@ federation (@T? = Nothing | Just T@).
-- Enforces bottom annihilation (@Just Never === Never@) and constructs a clean
-- exact 'JustForm' value (retaining any specification inside @value@ without
-- leaking an outer 'annotationSpecification').
makeJustValue :: InterpretedValue -> InterpretedValue
makeJustValue value = case exactValueForm value of
  Just NeverForm -> neverValue
  _ -> InterpretedValue
    { interpretedStoredForm = JustForm value
    , interpretedCarrier = mapCarrierInhabitation makeJustValue (interpretedCarrier value)
    , interpretedSemantics = JustSemantics (interpretedSemantics value)
    , interpretedStructuralPublicContract = decideClosedPublicResultContract value
    , interpretedAnnotations = emptyValueAnnotations
    }
  where
    mapCarrierInhabitation f carrier = case carrier of
      NonMapCarrier inhabitation -> NonMapCarrier (fmap f inhabitation)
      TotalMapCarrier cap valueMap len enum -> TotalMapCarrier cap valueMap len enum
      FederationMapCarrier cap valueMap fed inhabitation len enum ->
        FederationMapCarrier cap valueMap fed (fmap f inhabitation) len enum

-- | Directional @Maybe@ (@Nothing@ / @Just@) inclusion step for subfederation
-- and membership (@source@ inside @target@), matching the invariants of
-- @nothing := (Nothing? := ())@, @Just := T@, and @Maybe T := nothing | Just T@:
--   * @Nothing@ accepts @Nothing@ and bare @()@ ('isEmptyMap') and refutes
--     every other value (including @Just _@).
--   * @Just l@ inside @Just r@ recurses on @(l, r)@.
--   * @Just _@ is strictly required-tagged: both @Just _@ against a non-@Just@
--     target and a non-@Just@ source against @Just _@ are refuted.
data MaybeInclusionStep
  = MaybeInclusionProved
  | MaybeInclusionRefuted
  | MaybeInclusionRecur !InterpretedValue !InterpretedValue

stepMaybeInclusion
  :: InterpretedValue
  -> InterpretedValue
  -> Maybe MaybeInclusionStep
stepMaybeInclusion source target =
  case (exactValueForm source, exactValueForm target) of
    (Just NothingForm, Just NothingForm) -> Just MaybeInclusionProved
    (Just NothingForm, Just (JustForm _)) -> Just MaybeInclusionRefuted
    (Just (JustForm _), Just NothingForm) -> Just MaybeInclusionRefuted
    (Just (JustForm l), Just (JustForm r)) -> Just (MaybeInclusionRecur l r)
    (_, Just NothingForm)
      | isEmptyMap source -> Just MaybeInclusionProved
      | otherwise -> Just MaybeInclusionRefuted
    (_, Just (JustForm _)) -> Just MaybeInclusionRefuted
    (Just (JustForm _), _) -> Just MaybeInclusionRefuted
    _ -> Nothing

justUnderlying :: InterpretedValue -> Maybe InterpretedValue
justUnderlying value = case valueView value of
  ExactValue (JustForm inner) -> Just inner
  SpecifiedValue spec _ ->
    case justUnderlying (valueSpecificationTarget spec) of
      Just _ -> Just (valueSpecificationSourceValue spec)
      Nothing -> case spec of
        DirectSpecification direct
          | EvaluatedEitherMember DatraTrue _ <- evaluatedSpecificationMember direct
          , Just (EitherForm alts) <- exactValueForm (evaluatedSpecificationTarget direct)
          , Just NothingForm <- exactValueForm (evaluatedEitherLeft alts)
          , Just _ <- justUnderlying (evaluatedEitherRight alts) ->
              Just (evaluatedSpecificationSourceValue direct)
        _ -> Nothing
  _ -> Nothing

maybeUnderlying :: InterpretedValue -> Maybe InterpretedValue
maybeUnderlying value = case exactValueForm value of
  Just (EitherForm alternatives)
    | Just NothingForm <- exactValueForm (evaluatedEitherLeft alternatives) ->
        let present = evaluatedEitherRight alternatives
        in Just (maybe present id (justUnderlying present))
  _ -> Nothing

withIntegerRangeDescription
  :: IntegerRangeDescription
  -> InterpretedValue
  -> InterpretedValue
withIntegerRangeDescription description =
  modifyAnnotations (\anns -> anns { annotationIntegerRangeDescription = Just description })

-- | Attach the complete canonical-value witness produced by a non-@rule@
-- declaration without forcing presentation formatting or altering semantic
-- equality, specification, or subfederation.
withCanonicalValueWitness
  :: DeclarationCanonicalWitness
  -> InterpretedValue
  -> InterpretedValue
withCanonicalValueWitness witness =
  modifyAnnotations (\anns -> anns { annotationCanonicalWitness = Just witness })

interpretedValueKind :: InterpretedValue -> InterpretedValueKind
interpretedValueKind value
  | Just _ <- interpretedDependentDeclarationApplication value =
      FunctionValueKind
  | Just _ <- interpretedSpecification value =
      SpecificationValueKind
  | otherwise = case valueSourceForm value of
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

interpretedExplicitOrdinal
  :: InterpretedValue
  -> Maybe (FormulationLevel, Ordinal)
interpretedExplicitOrdinal value =
  case exactValueForm value of
    Just (ExplicitForm explicitValue) -> Just (explicitOrdinal explicitValue)
    _ -> Nothing

interpretedInteger :: InterpretedValue -> Maybe Integer
interpretedInteger value =
  case exactValueForm value of
    Just (IntegerForm integer) -> Just integer
    Just (IntegerLimitForm (FiniteInteger integer)) -> Just integer
    Just (ExplicitForm (EvaluatedExplicit level _ explicitValue))
      | isNaturalFormulationLevel level ->
          toInteger <$> naturalAtOrdinal (superEllipsisValueOrdinal explicitValue)
    _ -> Nothing

interpretedFormulationLevel :: InterpretedValue -> Maybe FormulationLevel
interpretedFormulationLevel value =
  case exactValueForm value of
    Just (FormulationForm formulation) ->
      Just (formulationLevelFromNatural (someSuperEllipsisLevel formulation))
    _ -> Nothing

interpretedRangeDescription
  :: InterpretedValue
  -> Maybe Range.SuperEllipsisRangeDescription
interpretedRangeDescription value =
  case exactValueForm value of
    Just (RangeForm valueRange) -> Just (rangeDescription valueRange)
    Just (NaturalRangeForm valueRange) ->
      Just (rangeDescription (naturalRangeAsEvaluatedRange valueRange))
    Just (ValuedNaturalRangeForm valueRange) ->
      Just (rangeDescription (valuedNaturalRangeAsEvaluatedRange valueRange))
    _ -> Nothing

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

explicitOrdinal :: EvaluatedExplicit -> (FormulationLevel, Ordinal)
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

evaluatedRangeLevel :: EvaluatedRange -> FormulationLevel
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
    naturalFormulationLevel
    ClippableRangeFederation
    (NaturalRange.naturalRangeEllipsisRange valueRange)

valuedNaturalRangeAsEvaluatedRange
  :: EvaluatedValuedNaturalRange
  -> EvaluatedRange
valuedNaturalRangeAsEvaluatedRange
    (EvaluatedValuedNaturalRange valueRange) =
  EvaluatedRange
    naturalFormulationLevel
    ExactRangeInsertion
    (ValuedNaturalRange.valuedNaturalRangeEllipsisRange valueRange)

valueRanges :: InterpretedValue -> Maybe [EvaluatedRange]
valueRanges value =
  case exactValueForm value of
    Just (RangeForm valueRange) -> Just [valueRange]
    Just (NaturalRangeForm valueRange) ->
      Just [naturalRangeAsEvaluatedRange valueRange]
    Just (ValuedNaturalRangeForm valueRange) ->
      Just [valuedNaturalRangeAsEvaluatedRange valueRange]
    Just (RangeConcatenationForm ranges _) -> Just ranges
    _ -> Nothing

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
