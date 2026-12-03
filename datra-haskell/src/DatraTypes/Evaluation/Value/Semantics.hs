-- | Source-independent semantic identity.
--
-- Runtime representations may retain evaluators, maps, and source provenance;
-- this module deliberately contains none of those.  It is the stable meaning
-- used by equality and specification. Source presentation is carried
-- separately by evaluated values.
module Evaluation.Value.Semantics
  ( IntegerLimit (..)
  , IdentifierDependency (..)
  , identifierDependencyStringFor
  , identifierDependencyRepresentativeString
  , identifierDependenciesCompatible
  , FunctionSource
  , ValueSemantics (..)
  , CanonicalResult (..)
  , canonicalResult
  ) where

import DatraTypes.FunctionSource (FunctionSource)
import DatraTypes.ExpressionBlock (ExpressionBlock)
import DatraTypes.NativeDeclarationHook (NativeDeclarationHook)
import BooleanType (DatraBoolean)
import DatraOrdinal (Ordinal)
import Evaluation.DatraType (PrimitiveType)
import IntegerRange qualified
import NaturalRange qualified
import Numeric.Natural (Natural)
import SuperEllipsisRange qualified as Range

data IntegerLimit
  = NegativeInfinity
  | FiniteInteger Integer
  | PositiveInfinity
  deriving (Eq, Ord, Show)

-- | Runtime string rule for an identifier type. The stable key makes two
-- dependent rules comparable for subfederation decisions; simple identifiers
-- additionally retain their literal string for source rendering.
data IdentifierDependency
  = SimpleIdentifierDependency
      { simpleIdentifierString :: String
      }
  | DependentArgumentDependency
      { dependentArgumentFamilyKey :: String
      , dependentArgumentStringFor :: CanonicalResult -> String
      }

identifierDependencyStringFor
  :: IdentifierDependency
  -> CanonicalResult
  -> String
identifierDependencyStringFor dependency value =
  case dependency of
    SimpleIdentifierDependency identifierString -> identifierString
    DependentArgumentDependency _ identifierStringFor ->
      identifierStringFor value

-- | Choose the string that can represent an identifier before a particular
-- federation member is known. A total underlying value supplies that member;
-- otherwise dependent arguments retain their stable family key.
identifierDependencyRepresentativeString
  :: IdentifierDependency
  -> Maybe CanonicalResult
  -> String
identifierDependencyRepresentativeString dependency selectedValue =
  case dependency of
    SimpleIdentifierDependency identifierString -> identifierString
    DependentArgumentDependency familyKey identifierStringFor ->
      case selectedValue of
        Just value -> identifierStringFor value
        Nothing -> familyKey

-- | Constant dependencies agree by identifier string. Dependent dependencies
-- are comparable when they carry the same stable family key.
identifierDependenciesCompatible
  :: IdentifierDependency
  -> IdentifierDependency
  -> Bool
identifierDependenciesCompatible left right =
  case (left, right) of
    (SimpleIdentifierDependency leftString,
      SimpleIdentifierDependency rightString) ->
        leftString == rightString
    (DependentArgumentDependency leftKey _,
      DependentArgumentDependency rightKey _) ->
        leftKey == rightKey
    _ -> False

-- | Semantic provenance retained after existential Atlas witnesses have been
-- erased. Evaluation modules inspect this structure and derive its canonical
-- result directly; preferred presentations belong to @val@ and are not stored
-- on ordinary evaluated values.
data ValueSemantics
  = NeverSemantics
  | OptionalAbsentSemantics
  | OptionalPresentSemantics ValueSemantics
  | BooleanSemantics DatraBoolean
  | CanonicalValueSemantics String ValueSemantics
  | PrimitiveTypeSemantics PrimitiveType
  | FunctionSemantics
      ValueSemantics ValueSemantics (Maybe FunctionSource)
  | FunctionBodySemantics FunctionSource
  | ExpressionBlockSemantics ExpressionBlock
  | ExpressionBlockTypeSemantics
  | NativeDependentDeclarationBranchSemantics
      NativeDeclarationHook
      [Either String Natural]
      [(Maybe String, ValueSemantics, ValueSemantics)]
  | ExplicitSemantics Natural Ordinal
  | IntegerSemantics Integer
  | IntegerLimitSemantics IntegerLimit
  | FormulationSemantics Natural
  | RangeSemantics Range.SuperEllipsisRangeDescription
  | NaturalRangeSemantics Natural NaturalRange.NaturalRangeTarget
  | ValuedNaturalRangeSemantics Natural NaturalRange.NaturalRangeTarget
  | NaturalTypeSemantics
  | IntegerRangeSemantics Integer IntegerRange.IntegerRangeTarget
  | ValuedIntegerRangeSemantics Integer IntegerRange.IntegerRangeTarget
  | IntegerLimitRangeSemantics IntegerLimit IntegerLimit
  | IntegerTypeSemantics
  | EitherSemantics ValueSemantics ValueSemantics
  | SkipSemantics ValueSemantics
  | RangeConcatenationSemantics [Range.SuperEllipsisRangeDescription]
  | ConcatenationSemantics [ValueSemantics]
  | AsciiStringSemantics String
  | IdentifierExpressionSemantics String
  | ToStringSemantics ValueSemantics
  | TemplateSemantics ValueSemantics
  | DependentSumSemantics String
  | DependentArgumentTypeSemantics
      IdentifierDependency
      ValueSemantics
      Bool
      Bool
  | IdentifierStringProjectionSemantics
      IdentifierDependency
      ValueSemantics
      Bool
  | AssignmentSemantics
      { assignmentIdentifierString :: String
      , assignmentTypeAnnotation :: ValueSemantics
      , assignmentGivenValue :: ValueSemantics
      }
  | CoalizationSemantics ValueSemantics
  | MapSemantics Natural [ValueSemantics]
  | ArgumentativeMapSemantics Bool [ValueSemantics]
  | SpecificationSemantics ValueSemantics ValueSemantics

-- | A normalized, source-independent representation of an evaluated value.
data CanonicalResult
  = CanonicalNever
  | CanonicalOptionalAbsent
  | CanonicalOptionalPresent CanonicalResult
  | CanonicalBoolean DatraBoolean
  | CanonicalNamedValue String
  | CanonicalPrimitiveType PrimitiveType
  | CanonicalFunction
      CanonicalResult CanonicalResult (Maybe FunctionSource)
  | CanonicalFunctionBody FunctionSource
  | CanonicalExpressionBlock ExpressionBlock
  | CanonicalExpressionBlockType
  | CanonicalNativeDependentDeclarationBranch
      NativeDeclarationHook
      [Either String Natural]
      [(Maybe String, CanonicalResult, CanonicalResult)]
  | CanonicalExplicit Natural Ordinal
  | CanonicalInteger Integer
  | CanonicalFormulation Natural
  | CanonicalRange Range.SuperEllipsisRangeDescription
  | CanonicalNaturalRange Natural NaturalRange.NaturalRangeTarget
  | CanonicalValuedNaturalRange Natural NaturalRange.NaturalRangeTarget
  | CanonicalNaturalType
  | CanonicalIntegerRange Integer IntegerRange.IntegerRangeTarget
  | CanonicalValuedIntegerRange Integer IntegerRange.IntegerRangeTarget
  | CanonicalIntegerLimit IntegerLimit
  | CanonicalIntegerLimitRange IntegerLimit IntegerLimit
  | CanonicalIntegerType
  | CanonicalEither CanonicalResult CanonicalResult
  | CanonicalSkip CanonicalResult
  | CanonicalRangeConcatenation [Range.SuperEllipsisRangeDescription]
  | CanonicalConcatenation [CanonicalResult]
  | CanonicalAsciiString String
  | CanonicalIdentifierExpression String
  | CanonicalToString CanonicalResult
  | CanonicalTemplate CanonicalResult
  | CanonicalDependentSum String
  | CanonicalSimpleIdentifierType
      { canonicalIdentifierString :: String
      , canonicalSimpleIdentifierTypeAnnotation :: CanonicalResult
      }
  | CanonicalDependentArgumentType String CanonicalResult
  | CanonicalIdentifierStringProjection String CanonicalResult
  | CanonicalAssignment
      { canonicalAssignmentIdentifierString :: String
      , canonicalAssignmentTypeAnnotation :: CanonicalResult
      , canonicalAssignmentGivenValue :: CanonicalResult
      }
  | CanonicalCoalization CanonicalResult
  | CanonicalMap Natural [CanonicalResult]
  | CanonicalArgumentativeMap Bool [CanonicalResult]
  | CanonicalSpecification CanonicalResult CanonicalResult
  deriving (Eq, Show)

canonicalResult :: ValueSemantics -> CanonicalResult
canonicalResult semantics =
  case semantics of
    NeverSemantics -> CanonicalNever
    OptionalAbsentSemantics -> CanonicalOptionalAbsent
    OptionalPresentSemantics underlying ->
      CanonicalOptionalPresent (recur underlying)
    BooleanSemantics flag -> CanonicalBoolean flag
    CanonicalValueSemantics name _ -> CanonicalNamedValue name
    PrimitiveTypeSemantics kind -> CanonicalPrimitiveType kind
    FunctionSemantics input output body ->
      CanonicalFunction
        (recur input) (recur output) body
    FunctionBodySemantics source -> CanonicalFunctionBody source
    ExpressionBlockSemantics block -> CanonicalExpressionBlock block
    ExpressionBlockTypeSemantics -> CanonicalExpressionBlockType
    NativeDependentDeclarationBranchSemantics hook template captures ->
      CanonicalNativeDependentDeclarationBranch hook template
        [ (name, recur schema, recur bound)
        | (name, schema, bound) <- captures
        ]
    ExplicitSemantics level value -> CanonicalExplicit level value
    IntegerSemantics value -> CanonicalInteger value
    IntegerLimitSemantics value -> CanonicalIntegerLimit value
    FormulationSemantics level -> CanonicalFormulation level
    RangeSemantics description -> CanonicalRange description
    NaturalRangeSemantics start target -> CanonicalNaturalRange start target
    ValuedNaturalRangeSemantics start target ->
      CanonicalValuedNaturalRange start target
    NaturalTypeSemantics -> CanonicalNaturalType
    IntegerRangeSemantics start target -> CanonicalIntegerRange start target
    ValuedIntegerRangeSemantics start target ->
      CanonicalValuedIntegerRange start target
    IntegerLimitRangeSemantics start target ->
      CanonicalIntegerLimitRange start target
    IntegerTypeSemantics -> CanonicalIntegerType
    EitherSemantics left right ->
      CanonicalEither (recur left) (recur right)
    SkipSemantics payload -> CanonicalSkip (recur payload)
    RangeConcatenationSemantics descriptions ->
      CanonicalRangeConcatenation descriptions
    ConcatenationSemantics members ->
      CanonicalConcatenation (map recur members)
    AsciiStringSemantics characters -> CanonicalAsciiString characters
    IdentifierExpressionSemantics identifier ->
      CanonicalIdentifierExpression identifier
    ToStringSemantics source -> CanonicalToString (recur source)
    TemplateSemantics source ->
      CanonicalTemplate (recur source)
    DependentSumSemantics source -> CanonicalDependentSum source
    DependentArgumentTypeSemantics dependency underlying isTotal _ ->
      let underlyingResult = recur underlying
      in case dependency of
        SimpleIdentifierDependency identifierString
          | isTotal ->
              CanonicalAssignment
                identifierString underlyingResult underlyingResult
          | otherwise ->
              CanonicalSimpleIdentifierType identifierString underlyingResult
        DependentArgumentDependency familyKey _ ->
          CanonicalDependentArgumentType familyKey underlyingResult
    IdentifierStringProjectionSemantics dependency underlying isTotal ->
      let underlyingResult = recur underlying
      in if isTotal
        then CanonicalAsciiString
          (identifierDependencyRepresentativeString
            dependency (Just underlyingResult))
        else CanonicalIdentifierStringProjection
          (identifierDependencyRepresentativeString dependency Nothing)
          underlyingResult
    AssignmentSemantics identifierString typeAnnotation givenValue ->
      CanonicalAssignment
        identifierString
        (recur typeAnnotation)
        (recur givenValue)
    CoalizationSemantics operand ->
      CanonicalCoalization (recur operand)
    MapSemantics cardinality components ->
      CanonicalMap cardinality (map recur components)
    ArgumentativeMapSemantics totalPages members ->
      CanonicalArgumentativeMap totalPages (map recur members)
    SpecificationSemantics source target ->
      canonicalSpecificationResult
        (recur source)
        (recur target)
  where
    recur = canonicalResult

-- Specifications into optional identifier slots have an assignment result
-- that carries the selected source values directly. This is semantic
-- structure, not a retained source spelling.
canonicalSpecificationResult
  :: CanonicalResult
  -> CanonicalResult
  -> CanonicalResult
canonicalSpecificationResult source target =
  case optionalAssignment source target of
    Just assignment -> assignment
    Nothing ->
      case (canonicalComponents source, canonicalComponents target) of
        (Just sourceMembers, Just targetMembers)
          | length sourceMembers == length targetMembers ->
              case sequence
                  (zipWith optionalAssignment sourceMembers targetMembers) of
                Just assignments -> CanonicalConcatenation assignments
                Nothing -> CanonicalSpecification source target
        _ -> CanonicalSpecification source target

canonicalComponents :: CanonicalResult -> Maybe [CanonicalResult]
canonicalComponents (CanonicalConcatenation members) = Just members
canonicalComponents (CanonicalMap _ members) = Just members
canonicalComponents _ = Nothing

optionalAssignment
  :: CanonicalResult
  -> CanonicalResult
  -> Maybe CanonicalResult
optionalAssignment source (CanonicalEither present missing) =
  case present of
    CanonicalSimpleIdentifierType identifierString typeAnnotation
      | typeAnnotation == missing ->
          Just (CanonicalEither
            (CanonicalAssignment
              identifierString
              typeAnnotation
              (optionalAssignmentValue
                identifierString typeAnnotation source))
            missing)
    CanonicalAssignment identifierString typeAnnotation _
      | typeAnnotation == missing ->
          Just (CanonicalEither
            (CanonicalAssignment
              identifierString
              typeAnnotation
              (optionalAssignmentValue
                identifierString typeAnnotation source))
            missing)
    _ -> Nothing
optionalAssignment _ _ = Nothing

optionalAssignmentValue
  :: String
  -> CanonicalResult
  -> CanonicalResult
  -> CanonicalResult
optionalAssignmentValue identifierString _typeAnnotation source =
  case source of
    CanonicalAssignment sourceString _ givenValue
      | sourceString == identifierString -> givenValue
    CanonicalEither
        (CanonicalAssignment sourceString sourceType givenValue)
        sourceMissing
      | sourceString == identifierString
      , sourceType == sourceMissing -> givenValue
    _ -> source
