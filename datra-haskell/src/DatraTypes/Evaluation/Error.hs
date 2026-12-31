-- | Domain failures produced while evaluating Datra values. Rendering and
-- locale selection deliberately live outside this module.
module Evaluation.Error
  ( InterpretedValueKind (..)
  , ValuePresentation (..)
  , PresentationOutcome (..)
  , InterpretingError (..)
  , FunctionFailure (..)
  , ModuleEvaluationFailure (..)
  , NameOverlap (..)
  , checkDistinctPairs
  , requireDisjointNameOverlap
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
  ) where

import DatraLanguage.AST (Expression, SimpleIdentifierString)
import DatraOrdinal (Ordinal)
import DatraTypes.Strings.Internal.Text (NonEmptyDatraString)
import Evaluation.Specification.Decision (Decision (..))
import MapOperators.AccessOperator (AccessError)
import Numeric.Natural (Natural)
import SuperEllipsisRange
  ( SuperEllipsisRangeConcatError
  , SuperEllipsisRangeError
  )

data InterpretedValueKind
  = FunctionValueKind
  | ExpressionBlockValueKind
  | DeclarationExpressionValueKind
  | NaturalValueKind
  | IntegerValueKind
  | BooleanValueKind
  | EitherValueKind
  | ExplicitOrdinalValueKind
  | FormulationValueKind
  | RangeValueKind
  | RangeConcatenationValueKind
  | AsciiStringValueKind
  | IdentifierExpressionValueKind
  | DependentArgumentTypeValueKind
  | MapValueKind
  | SpecificationValueKind
  deriving (Eq, Show)

-- | Source presentation is an explicit capability, independent of semantic
-- identity. A value can be presented either by the simple identifier supplied
-- by a non-@rule@ declaration or by normalized Datra syntax.
data ValuePresentation
  = DeclarationPresentation SimpleIdentifierString
  | NaturalPresentation !Natural
  | NegatedPresentation !ValuePresentation
  | FunctionTypePresentation !ValuePresentation !ValuePresentation
  | DeclarationEntryPresentation !NonEmptyDatraString !Bool !ValuePresentation
  | SequencePresentation ![ValuePresentation]
  | ASTPresentation Expression
  deriving (Eq, Show)

-- | Total presentation outcome separating available source presentations from
-- values without a canonical form yet. Only outer rendering boundaries project
-- 'PresentationUnavailable' into 'TemporaryCanonicalPresentationUnavailable'.
data PresentationOutcome
  = Presented !ValuePresentation
  | PresentationUnavailable !InterpretedValueKind
  deriving (Eq, Show)

data AtlasMapFederationOperation
  = AtlasMapFederationConcatenation
  | AtlasMapFederationAccess
  | AtlasMapFederationSpecification
  | AtlasMapFederationSubfederation
  deriving (Eq, Show)

data AtlasMapFederationRefutation
  = AtlasMapFederationConcatenationCollision Integer
  | AtlasMapFederationAccessHasEmptyCounterexample
  | AtlasMapFederationSpecificationHasNoMatchingMember
  | AtlasMapFederationSubfederationHasMissingMember
  deriving (Eq, Show)

data AtlasMapFederationUncertainty
  = NoAtlasMapFederationDecisionProcedure AtlasMapFederationOperation
  deriving (Eq, Show)

-- | Semantic overload failures. These constructors are used for evaluator
-- control flow; localized prose belongs exclusively to diagnostics modules.
data OverloadFailure
  = OverloadNoMatch
  | OverloadNamedPrivateSlot
  | OverloadAmbiguousWithoutWrittenOrder
  | OverloadAmbiguousWrittenOrder
  | OverloadMissingRequiredSlot
  | OverloadSkippedRequiredSlot
  | OverloadChangedDefault
  deriving (Eq, Show)

overloadFailureIsAmbiguous :: OverloadFailure -> Bool
overloadFailureIsAmbiguous failure =
  case failure of
    OverloadAmbiguousWithoutWrittenOrder -> True
    OverloadAmbiguousWrittenOrder -> True
    _ -> False

-- | Typed failure at the function-call preparation boundary, separating plain
-- mismatches (eligible for alternate overload branches or erased-identifier
-- retry) from ambiguity, incomplete required slots, and hard failures (which
-- abort immediately).
data CallPreparationFailure
  = CallAlternativeMismatch
  | CallAlternativeAmbiguous
  | CallAlternativeIncomplete !OverloadFailure
  | CallHardFailure !InterpretingError
  deriving (Eq, Show)

-- | Exhaustive classifier over 'InterpretingError' (zero wildcard fallback)
-- projecting specification/overload failures into 'CallPreparationFailure'.
toCallPreparationFailure :: InterpretingError -> CallPreparationFailure
toCallPreparationFailure err = case err of
  AtlasMapFederationOperationRefuted refutation -> case refutation of
    AtlasMapFederationSpecificationHasNoMatchingMember -> CallAlternativeMismatch
    AtlasMapFederationSubfederationHasMissingMember -> CallAlternativeMismatch
    AtlasMapFederationConcatenationCollision _ -> CallHardFailure err
    AtlasMapFederationAccessHasEmptyCounterexample -> CallHardFailure err
  GivenValueOutsideTypeAnnotation {} -> CallAlternativeMismatch
  IdentifierStringMismatch {} -> CallAlternativeMismatch
  IntermediateTypeAnnotationOutsideTarget {} -> CallAlternativeMismatch
  ExpectedExpressionBlock _ -> CallAlternativeMismatch
  ExpectedPrimitiveType -> CallAlternativeMismatch
  ExpectedTotalAtlasMap _ -> CallAlternativeMismatch
  OverloadError failure -> case failure of
    OverloadNoMatch -> CallAlternativeMismatch
    OverloadMissingRequiredSlot -> CallAlternativeIncomplete failure
    OverloadSkippedRequiredSlot -> CallAlternativeIncomplete failure
    OverloadAmbiguousWithoutWrittenOrder -> CallAlternativeAmbiguous
    OverloadAmbiguousWrittenOrder -> CallAlternativeAmbiguous
    OverloadNamedPrivateSlot -> CallHardFailure err
    OverloadChangedDefault -> CallHardFailure err
  FunctionEvaluationFailed failure -> case failure of
    NoApplicableFunctionAlternative -> CallAlternativeMismatch
    FunctionSignatureVarianceViolation -> CallAlternativeMismatch
    ExpectedFunctionValue -> CallAlternativeMismatch
    NoMatchingFunctionSpecificationAlternative -> CallAlternativeMismatch
    AmbiguousFunctionSumApplication -> CallHardFailure err
    AmbiguousFunctionArgumentBindings -> CallHardFailure err
    FunctionSpecificationUndecidable _ _ -> CallHardFailure err
    EmptyFunctionSum -> CallHardFailure err
    AmbiguousFunctionSpecification -> CallHardFailure err
    FunctionArgumentPageUnavailable _ -> CallHardFailure err
    ExpectedFunctionType -> CallHardFailure err
  AtlasMapFederationOperationUndecidable _ -> CallHardFailure err
  MapLengthFailed _ -> CallHardFailure err
  ModuleEvaluationFailed _ -> CallHardFailure err
  TemporaryCanonicalPresentationUnavailable _ -> CallHardFailure err
  OperationHasNoEffect -> CallHardFailure err
  SingletonTypeAnnotation -> CallHardFailure err
  OverlappingNames _ -> CallHardFailure err
  NonInjectiveDeclaration _ -> CallHardFailure err
  OverlappingBindings _ -> CallHardFailure err
  AmbiguousStrictImport _ -> CallHardFailure err
  InconsistentShadowing _ -> CallHardFailure err
  UnknownIdentifier _ -> CallHardFailure err
  PrivateParameterCannotBeOptional _ -> CallHardFailure err
  GenericIntroductionOutsideFunctionType _ -> CallHardFailure err
  ForwardGenericBoundReference _ _ -> CallHardFailure err
  ExpectedNaturalExponent _ -> CallHardFailure err
  NumericalOperationImpossible {} -> CallHardFailure err
  ExpectedInsertionOperand _ -> CallHardFailure err
  RangeConstructionRejected _ -> CallHardFailure err
  RangeConcatenationRejected _ -> CallHardFailure err
  RedundantConcatenation -> CallHardFailure err
  AccessRejected _ -> CallHardFailure err
  EitherAlternativesNotDistinct -> CallHardFailure err
  AmbiguousStringTemplate -> CallHardFailure err
  LookupRequiresString _ -> CallHardFailure err
  LookupCaptureHasNoGenericMapView _ _ -> CallHardFailure err
  InvalidAsciiStringCharacter _ -> CallHardFailure err

-- | Project a 'CallPreparationFailure' back into a user-facing
-- 'InterpretingError' when no further overload alternative exists.
callPreparationError :: CallPreparationFailure -> InterpretingError
callPreparationError failure = case failure of
  CallAlternativeMismatch -> FunctionEvaluationFailed NoApplicableFunctionAlternative
  CallAlternativeAmbiguous -> FunctionEvaluationFailed AmbiguousFunctionArgumentBindings
  CallAlternativeIncomplete overloadFailure -> OverloadError overloadFailure
  CallHardFailure err -> err

data FunctionFailure
  = AmbiguousFunctionSumApplication
  | AmbiguousFunctionArgumentBindings
  | NoApplicableFunctionAlternative
  | FunctionSignatureVarianceViolation
  | FunctionSpecificationUndecidable !PresentationOutcome !PresentationOutcome
  | ExpectedFunctionValue
  | EmptyFunctionSum
  | NoMatchingFunctionSpecificationAlternative
  | AmbiguousFunctionSpecification
  | FunctionArgumentPageUnavailable Natural
  | ExpectedFunctionType
  deriving (Eq, Show)

data ModuleEvaluationFailure
  = ModuleRequiresIdentifierBinderFederation
  deriving (Eq, Show)

data NameOverlap = NameOverlap
  { nameOverlapWitness :: Maybe String
  , nameOverlapProviders :: Maybe (Expression, Expression)
  }
  deriving (Eq, Show)

data DeclarationInjectivityFailure
  = DeclarationValueCollision
      { declarationCollisionNames :: Maybe (String, String)
      , declarationCollisionValue :: Maybe PresentationOutcome
      , declarationCollisionProviders :: Maybe (Expression, Expression)
      }
  | DeclarationInjectivityUndecidable
      { declarationInjectivityProviders :: Maybe (Expression, Expression)
      }
  deriving (Eq, Show)

data MapLengthFailure
  = IndeterminateMapLength
  | MapLengthExceedsNaturalLimit Ordinal
  deriving (Eq, Show)

data InterpretingError
  = MapLengthFailed MapLengthFailure
  | FunctionEvaluationFailed FunctionFailure
  | ModuleEvaluationFailed ModuleEvaluationFailure
  | ExpectedPrimitiveType
  | ExpectedExpressionBlock InterpretedValueKind
  -- Temporary migration boundary. Remove once every value producer owns a
  -- DeclarationPresentation or ASTPresentation.
  | TemporaryCanonicalPresentationUnavailable InterpretedValueKind
  | OverloadError OverloadFailure
  | OperationHasNoEffect
  | SingletonTypeAnnotation
  | OverlappingNames NameOverlap
  | NonInjectiveDeclaration DeclarationInjectivityFailure
  | OverlappingBindings String
  | AmbiguousStrictImport String
  | InconsistentShadowing String
  | UnknownIdentifier String
  | PrivateParameterCannotBeOptional String
  | GenericIntroductionOutsideFunctionType String
  | ForwardGenericBoundReference String String
  | ExpectedNaturalExponent InterpretedValueKind
  | NumericalOperationImpossible
      { impossibleNumericalLeftOperand :: !PresentationOutcome
      , impossibleNumericalRightOperand :: !PresentationOutcome
      }
  | ExpectedInsertionOperand InterpretedValueKind
  | ExpectedTotalAtlasMap InterpretedValueKind
  | RangeConstructionRejected SuperEllipsisRangeError
  | RangeConcatenationRejected SuperEllipsisRangeConcatError
  | RedundantConcatenation
  | AccessRejected AccessError
  | GivenValueOutsideTypeAnnotation
      { expectedTypeAnnotation :: !PresentationOutcome
      , givenValue :: !PresentationOutcome
      }
  | IdentifierStringMismatch
      { expectedIdentifierString :: String
      , givenIdentifierString :: String
      }
  | IntermediateTypeAnnotationOutsideTarget
      { expectedTargetTypeAnnotation :: !PresentationOutcome
      , givenIntermediateTypeAnnotation :: !PresentationOutcome
      }
  | AtlasMapFederationOperationRefuted AtlasMapFederationRefutation
  | AtlasMapFederationOperationUndecidable AtlasMapFederationUncertainty
  | EitherAlternativesNotDistinct
  | AmbiguousStringTemplate
  | LookupRequiresString InterpretedValueKind
  | LookupCaptureHasNoGenericMapView !Natural !PresentationOutcome
  | InvalidAsciiStringCharacter Char
  deriving (Eq, Show)

checkDistinctPairs :: (a -> a -> Either e ()) -> [a] -> Either e ()
checkDistinctPairs _ [] = Right ()
checkDistinctPairs check (first : rest) = do
  mapM_ (check first) rest
  checkDistinctPairs check rest

requireDisjointNameOverlap
  :: Decision (Maybe String)
  -> Maybe (Expression, Expression)
  -> Either InterpretingError ()
requireDisjointNameOverlap decision providers = case decision of
  DecisionRefuted -> Right ()
  DecisionProved witness -> Left (OverlappingNames (NameOverlap witness providers))
  DecisionUndecidable -> Left (OverlappingNames (NameOverlap Nothing providers))
