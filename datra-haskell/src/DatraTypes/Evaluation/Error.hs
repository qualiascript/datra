-- | Domain failures produced while evaluating Datra values. Rendering and
-- locale selection deliberately live outside this module.
module Evaluation.Error
  ( InterpretedValueKind (..)
  , InterpretingError (..)
  , FunctionFailure (..)
  , ModuleEvaluationFailure (..)
  , NamedAccessFailure (..)
  , NameOverlap (..)
  , checkDistinctPairs
  , requireDisjointNameOverlap
  , DeclarationInjectivityFailure (..)
  , MapLengthFailure (..)
  , OverloadFailure (..)
  , overloadFailureIsAmbiguous
  , AtlasMapFederationOperation (..)
  , AtlasMapFederationRefutation (..)
  , AtlasMapFederationUncertainty (..)
  ) where

import DatraLanguage.AST (Expression)
import DatraOrdinal (Ordinal)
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

data FunctionFailure
  = AmbiguousFunctionSumApplication
  | AmbiguousFunctionArgumentBindings
  | NoApplicableFunctionAlternative
  | FunctionSignatureVarianceViolation
  | FunctionSpecificationUndecidable String String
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

data NamedAccessFailure
  = NamedFieldNotFound String
  | NamedFieldMapNotInspectable
  | NamedAccessRequiresFiniteMap
  deriving (Eq, Show)

data NameOverlap = NameOverlap
  { nameOverlapWitness :: Maybe String
  , nameOverlapProviders :: Maybe (Expression, Expression)
  }
  deriving (Eq, Show)

data DeclarationInjectivityFailure
  = DeclarationValueCollision
      { declarationCollisionNames :: Maybe (String, String)
      , declarationCollisionValue :: Maybe String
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
  = NamedAccessFailed NamedAccessFailure
  | MapLengthFailed MapLengthFailure
  | FunctionEvaluationFailed FunctionFailure
  | ModuleEvaluationFailed ModuleEvaluationFailure
  | ExpectedPrimitiveType
  | ExpectedExpressionBlock InterpretedValueKind
  -- Temporary migration boundary. Remove once every value producer owns a
  -- DeclarationPresentation or ASTPresentation.
  | TemporaryCanonicalPresentationUnavailable InterpretedValueKind
  | OverloadError OverloadFailure
  | OperationHasNoEffect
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
      { impossibleNumericalLeftOperand :: String
      , impossibleNumericalRightOperand :: String
      }
  | ExpectedInsertionOperand InterpretedValueKind
  | ExpectedTotalAtlasMap InterpretedValueKind
  | RangeConstructionRejected SuperEllipsisRangeError
  | RangeConcatenationRejected SuperEllipsisRangeConcatError
  | RedundantConcatenation
  | AccessRejected AccessError
  | GivenValueOutsideTypeAnnotation
      { expectedTypeAnnotation :: String
      , givenValue :: String
      }
  | IdentifierStringMismatch
      { expectedIdentifierString :: String
      , givenIdentifierString :: String
      }
  | IntermediateTypeAnnotationOutsideTarget
      { expectedTargetTypeAnnotation :: String
      , givenIntermediateTypeAnnotation :: String
      }
  | AtlasMapFederationOperationRefuted AtlasMapFederationRefutation
  | AtlasMapFederationOperationUndecidable AtlasMapFederationUncertainty
  | EitherAlternativesNotDistinct
  | AmbiguousStringTemplate
  | LookupRequiresString InterpretedValueKind
  | LookupCaptureHasNoGenericMapView Natural (Either InterpretingError String)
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
