-- | Domain failures produced while evaluating Datra values. Rendering and
-- locale selection deliberately live outside this module.
module Evaluation.Error
  ( InterpretedValueKind (..)
  , InterpretingError (..)
  , FunctionFailure (..)
  , ModuleEvaluationFailure (..)
  , NamedAccessFailure (..)
  , NameOverlap (..)
  , MapLengthFailure (..)
  , OverloadFailure (..)
  , overloadFailureIsAmbiguous
  , AtlasMapFederationOperation (..)
  , AtlasMapFederationRefutation (..)
  , AtlasMapFederationUncertainty (..)
  ) where

import DatraLanguage.AST (Expression)
import DatraOrdinal (Ordinal)
import MapOperators.AccessOperator (AccessError)
import Numeric.Natural (Natural)
import SuperEllipsisRange
  ( SuperEllipsisRangeConcatError
  , SuperEllipsisRangeError
  )

data InterpretedValueKind
  = FunctionValueKind
  | ExpressionBlockValueKind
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
  = MissingNativeArgument String
  | AmbiguousFunctionSumApplication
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
  = StandardLibraryParseFailure FilePath String
  | ModuleRequiresIdentifierBinderFederation
  | ModuleRequiresNamedExports
  deriving (Eq, Show)

data NamedAccessFailure
  = NamedFieldNotFound String
  | NamedFieldMapNotInspectable
  | NamedAccessRequiresFiniteMap
  deriving (Eq, Show)

data NameOverlap = NameOverlap
  { nameOverlapWitness :: Maybe String
  , nameOverlapDeclarations :: Maybe (Expression, Expression)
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
  -- ValPresentation or ASTPresentation.
  | TemporaryCanonicalPresentationUnavailable InterpretedValueKind
  | OverloadError OverloadFailure
  | OperationHasNoEffect
  | OverlappingNames NameOverlap
  | OverlappingBindings String
  | AmbiguousStrictImport String
  | InconsistentShadowing String
  | UnknownIdentifier String
  | PrivateParameterCannotBeOptional String
  | GenericIntroductionOutsideFunctionType String
  | DuplicateGenericIdentifier String
  | ForwardGenericBoundReference String String
  | GenericIdentifierOverlap String
  | GenericIdentifierDisjointnessUndecidable String
  | ExpectedNaturalExponent InterpretedValueKind
  | IndeterminateInfinityOperation
      { indeterminateLeftOperand :: String
      , indeterminateRightOperand :: String
      }
  | ExpectedInsertionOperand InterpretedValueKind
  | ExpectedTotalAtlasMap InterpretedValueKind
  | RangeConstructionRejected SuperEllipsisRangeError
  | RangeConcatenationRejected SuperEllipsisRangeConcatError
  | RedundantConcatenation
  | RedundantAssignment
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
  -- TODO: replace this boundary with the structural insertion decision
  -- described in docs/DEPENDENT_DECLARATION_INJECTIVITY.md.
  | InjectiveValueConstructionNotImplemented
  | EitherAlternativesNotDistinct
  | AmbiguousStringTemplate
  | LookupRequiresString InterpretedValueKind
  | LookupCaptureHasNoGenericMapView Natural String
  | InvalidAsciiStringCharacter Char
  deriving (Eq, Show)
