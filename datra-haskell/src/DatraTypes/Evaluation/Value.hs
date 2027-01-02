-- | Internal runtime representation shared by DatraTypes evaluation modules.
-- Constructors stay internal; the public 'DatraTypes' module exposes only the
-- observations and checked operations needed by the AST interpreter.
module Evaluation.Value
  ( -- * Datra type tags & levels
    AtlasPageCountTag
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
    -- * Slot bindings
  , module Evaluation.Slot
    -- * Evaluation identities
  , EvaluationIdentity
  , IdentityFork ((:&))
  , rootEvaluationIdentity
  , hostEvaluationIdentity
  , moduleEvaluationIdentity
  , rewriteEvaluationIdentity
  , forkIdentities
  , slotEvaluationIdentity
  , indexedEvaluationIdentities
    -- * Semantics & template types
  , PrimitiveFunctionBodyKind (..)
  , FunctionBodyIdentity
  , makeClosedBlockBody
  , makePrimitiveFunctionBodyIdentity
  , opaqueFunctionBodyIdentity
  , functionBodyClosedBlock
  , functionBodyHasEqualityEvidence
  , semanticsProveEqual
  , decideSemanticEquality
  , module IntegerLimit
  , RangeDirection (..)
  , IntegerRangeEndpoint (..)
  , IntegerRangeDescription (..)
  , DynamicScopeLabel (..)
  , DeclarationOccurrenceTag
  , DeclarationOccurrence (..)
  , occurrenceScopeLabel
  , SymbolicTermF (..)
  , canonicalLessThanTerm
  , canonicalLessOrEqualTerm
  , negateSymbolicTerm
  , ValueSemantics (..)
  , CompiledTemplateResult
  , NonEmptyStringLang
  , SomeSuperEllipsisInsertion
  , OrdinalSequence (..)
  , emptyOrdinalSequence
  , singletonOrdinalSequence
  , appendOrdinalSequence
  , ordinalSequenceFromList
    -- * Value types & foundational core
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
  , CollectionDependentSumKind (..)
  , CollectionDependentSum (..)
  , ExistentialPackageView (..)
  , DependentSumView (..)
  , InterpretedTotalAtlasMap (..)
  , EvaluatedAtlasMapFederationMember (..)
  , EvaluatedSpecification (..)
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
  , EvaluatedExpressionBlockClosure
  , blockClosureSource
  , blockClosureInputs
  , blockClosureProviders
  , BlockScopes (..)
  , EvaluatedExpressionBlockOrigin
  , blockOriginScopes
  , blockOriginDeclarations
  , blockOriginResult
  , EvaluatedExpressionBlock
  , SymbolicTerm
  , ValueForm (..)
  , ValueSpecification (..)
  , valueSpecificationTarget
  , valueSpecificationSourceValue
  , ValueView (..)
  , InsertionCapability (..)
  , InterpretedMap (..)
  , NamedMember (..)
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
  , PreparedBranchCache
  , DeclarationNameEvidence
  , declarationNameSelector
  , declarationBranchCaches
  , declarationCanonicalEvidence
  , declarationMemoizedImplementation
  , EvaluatedDependentDeclarationImplementation (..)
  , EvaluatedDependentDeclarationBranch (..)
  , ScopeActivation
  , initialScopeActivation
  , enterScopeActivation
  , currentScopeLabel
  , activationContains
  , ScopeConstraints
  , emptyScopeConstraints
  , scopeConstraintsAreEmpty
  , DeclarationEvidencePolicy
  , noDeclarationEvidence
  , makeDeclarationEvidencePolicy
  , applyDeclarationEvidencePolicy
  , withDeclarationEvidencePolicy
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
  , DeclarationGroup
  , ScopeProtection
  , scopeProtectionOccurrences
  , LazyMember (..)
  , NamedNamespace (..)
  , OrdinalMemberProjection
  , OrdinalAvailability (..)
  , DeclarationFamilyEnumeration (..)
  , DependentDeclarationFamily (..)
  , InterpretedAtlasMapFederationPrimitive (..)
  , InterpretedAtlasMapFederation
  , CoalizedMapView (..)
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
  , isEmptyMap
  , anyTypeValue
  , ordinalTypeValue
  , rangePrimitiveTypeValue
  , rangeTypeValue
  , valuedRangeTypeValue
  , syntaxCategoryTypeValue
  , interpretedScopeProtection
  , protectInterpretedValue
  , protectWithOccurrence
  , inheritScopeProtection
  , withoutScopeProtection
  , decideClosedPublicResultContract
  , lazyOrderContract
  , withSpecificationTargetEvidence
  , orderedAtlasMapView
  , withCoalizedMapView
  , withDeferredCoalizedMapView
  , withSelfCoalizedEnumeration
  , interpretedCoalizedMapView
  , interpretedCoalizedMapViewChecked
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
  , interpretedCanonicalValueWitness
  , interpretedTypeFamily
  , interpretedValueHasTotalMap
  , interpretedValueInhabitation
  , uniqueInhabitant
  , requireNonSingletonTypeAnnotation
  , interpretedValueKind
  , interpretedStringTemplate
  , interpretedSpecificationTargetEvidence
  , interpretedMapFinalOrderType
  , interpretedMapValueAt
  , interpretedMapValueAtChecked
  , emptyInterpretedMap
  , singletonMap
    -- * Domain submodules
  , module Evaluation.Value.Block
  , module Evaluation.Value.Declaration
  , module Evaluation.Value.Function
  , module Evaluation.Value.Optional
  , module Evaluation.Value.Range
  ) where

import AtlasMapFederationExpression
  ( AtlasMapFederationExpression (SingletonAtlasMapFederation)
  )
import Data.Maybe (isJust)
import Data.Set (Set)
import Data.Set qualified as Set
import DatraOrdinal (Ordinal, isZeroOrdinal, ordinalLT)
import DatraTypes.EvaluationIdentity
import DatraTypes.Strings.Internal.Lang (NonEmptyStringLang)
import DatraTypes.Strings.Internal.Template
  ( CompiledStringTemplate
  , CompiledTemplateResult
  )
import Evaluation.DatraType
import Evaluation.Error (InterpretingError (..))
import Evaluation.Inhabitation
  ( FederationInhabitation (..)
  , uniqueInhabitantFrom
  )
import Evaluation.Slot
import Evaluation.Value.Block
import Evaluation.Value.Declaration
import Evaluation.Value.Function
import Evaluation.Value.Optional
import Evaluation.Value.Range
import Evaluation.Value.Semantics
import IntegerLimit
  ( IntegerLimit
  , foldIntegerLimit
  , integerLimitAdd
  , integerLimitComplement
  , integerLimitDivExact
  , integerLimitFromComplement
  , integerLimitFromInteger
  , integerLimitFromNatural
  , integerLimitIsFinite
  , integerLimitIsInfinite
  , integerLimitIsMinusOne
  , integerLimitIsNegative
  , integerLimitIsNegativeInfinity
  , integerLimitIsNonNegative
  , integerLimitIsOne
  , integerLimitIsPositive
  , integerLimitIsPositiveInfinity
  , integerLimitIsZero
  , integerLimitMul
  , integerLimitNegate
  , integerLimitPow
  , integerLimitPred
  , integerLimitSign
  , integerLimitSub
  , integerLimitSucc
  , integerLimitToFiniteInteger
  , integerLimitToFiniteNatural
  , minusOneLimit
  , negativeInfinityLimit
  , oneLimit
  , positiveInfinityLimit
  , zeroLimit
  )
import Evaluation.Value.Types
import OrdinalEnumeration (ordinalEnumeration)
import OrdinalSequence
  ( OrdinalSequence (..)
  , appendOrdinalSequence
  , emptyOrdinalSequence
  , ordinalSequenceFromList
  , singletonOrdinalSequence
  )
import SuperEllipsisInsertion (SomeSuperEllipsisInsertion)

withDeclarationEvidencePolicy :: DeclarationEvidencePolicy -> Scope -> Scope
withDeclarationEvidencePolicy policy scope = scope { scopeEvidencePolicy = policy }

initialScopeActivation :: ScopeActivation
initialScopeActivation = ScopeActivation (DynamicScopeLabel rootEvaluationIdentity) Nothing

enterScopeActivation :: EvaluationIdentity -> ScopeActivation -> ScopeActivation
enterScopeActivation identity activation =
  ScopeActivation (DynamicScopeLabel identity) (Just activation)

currentScopeLabel :: ScopeActivation -> DynamicScopeLabel
currentScopeLabel (ScopeActivation label _) = label

activationContains :: DynamicScopeLabel -> ScopeActivation -> Bool
activationContains target = go
  where
    go (ScopeActivation label parent) =
      label == target || maybe False go parent

protectInterpretedValue
  :: Set DeclarationOccurrence
  -> InterpretedValue
  -> InterpretedValue
protectInterpretedValue occurrences value
  | Set.null occurrences = value
  | otherwise = modifyAnnotations (\anns -> anns
      { annotationScopeProtection = Just $ ScopeProtection $
          maybe occurrences (Set.union occurrences . scopeProtectionOccurrences)
            (annotationScopeProtection anns)
      }) value

protectWithOccurrence
  :: DeclarationOccurrence
  -> InterpretedValue
  -> InterpretedValue
protectWithOccurrence = protectInterpretedValue . Set.singleton

inheritScopeProtection :: InterpretedValue -> InterpretedValue -> InterpretedValue
inheritScopeProtection fallback value =
  case interpretedScopeProtection fallback of
    Nothing -> value
    Just protection -> protectInterpretedValue (scopeProtectionOccurrences protection) value

withoutScopeProtection :: InterpretedValue -> InterpretedValue
withoutScopeProtection =
  modifyAnnotations (\anns -> anns { annotationScopeProtection = Nothing })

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

interpretedLengthable :: InterpretedValue -> Maybe Lengthable
interpretedLengthable value = case effectiveCarrier value of
  NonMapCarrier _ -> Nothing
  TotalMapCarrier _ valueMap DefinedInterpretedMapLength _ ->
    Just (Lengthable (interpretedMapFinalOrderType valueMap))
  TotalMapCarrier _ _ IndeterminateInterpretedMapLength _ -> Nothing
  FederationMapCarrier _ valueMap _ _ DefinedInterpretedMapLength _ ->
    Just (Lengthable (interpretedMapFinalOrderType valueMap))
  FederationMapCarrier _ _ _ _ IndeterminateInterpretedMapLength _ -> Nothing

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

interpretedStringTemplate
  :: InterpretedValue
  -> Maybe (CompiledStringTemplate InterpretedValue)
interpretedStringTemplate value = case exactValueForm value of
  Just (StringTemplateForm template) -> Just template
  _ -> Nothing

-- | A lazily indexed Atlas map. This is the erased runtime presentation of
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
