-- | Source-independent semantic identity.
--
-- Runtime representations may retain evaluators, maps, and source provenance;
-- this module deliberately contains none of those.  It is the stable meaning
-- used by equality and specification. Source presentation is carried
-- separately by evaluated values.
module Evaluation.Value.Semantics
  ( IntegerLimit (..)
  , RangeDirection (..)
  , IntegerRangeEndpoint (..)
  , IntegerRangeDescription (..)
  , DependentArgumentIdentity (..)
  , IdentifierDependency (..)
  , identifierDependenciesCompatible
  , FunctionSource
  , ValueSemantics (..)
  , CanonicalResult (..)
  , canonicalResult
  , canonicalResultsProveEqual
  , decideCanonicalEquality
  ) where

import DatraTypes.FunctionSource (FunctionSource, functionSourceHasEqualityEvidence)
import DatraTypes.ExpressionBlock (ExpressionBlock)
import DatraTypes.NativeDeclarationHook (NativeDeclarationHook)
import DatraTypes.Strings.Internal.Lang (NonEmptyStringLang, StringLang)
import DatraTypes.Strings.Internal.Text (NonEmptyDatraString)
import DatraLanguage.AST (DeclarationModifier, DependentDeclaration, Expression, IdentifierExpression)
import BooleanType (DatraBoolean)
import DatraOrdinal (Ordinal)
import Evaluation.DatraType (IntegerRangeKind, PrimitiveType)
import Evaluation.Specification.Decision (Decision (..))
import IntegerRange qualified
import NaturalRange qualified
import Numeric.Natural (Natural)
import SuperEllipsisRange qualified as Range

data IntegerLimit
  = NegativeInfinity
  | FiniteInteger Integer
  | PositiveInfinity
  deriving (Eq, Ord, Show)

data RangeDirection
  = RangeUpwards
  | RangeDownwards
  deriving (Eq, Ord, Show)

-- | Distinguish finite/infinite inclusive targets (@to k@, @to Infinity@,
-- @to -Infinity@) from open directional bounds (@up@ excludes @+Infinity@,
-- @down@ excludes @-Infinity@).
data IntegerRangeEndpoint
  = IntegerRangeBounded IntegerLimit
  | IntegerRangeDirectional RangeDirection
  deriving (Eq, Ord, Show)

data IntegerRangeDescription = IntegerRangeDescription
  { integerRangeDescriptionKind :: IntegerRangeKind
  , integerRangeDescriptionOrigin :: Integer
  , integerRangeDescriptionEndpoint :: IntegerRangeEndpoint
  }
  deriving (Eq, Ord, Show)

-- | A naming rule has structural identity when its complete federation is
-- fixed or its expression is closed over the supplied witness.
data DependentArgumentIdentity
  = FixedIdentifierNameIdentity CanonicalResult
  | SourceIdentifierNameIdentity Expression
  | OpaqueIdentifierNameIdentity
  deriving (Eq, Show)

data IdentifierDependency
  = SimpleIdentifierDependency
      { simpleIdentifierString :: String
      }
  | DependentArgumentDependency DependentArgumentIdentity

-- | Constant dependencies agree by identifier string. Dependent dependencies
-- are comparable when their typed family witnesses agree.
identifierDependenciesCompatible
  :: IdentifierDependency
  -> IdentifierDependency
  -> Bool
identifierDependenciesCompatible left right =
  case (left, right) of
    (SimpleIdentifierDependency leftString,
      SimpleIdentifierDependency rightString) ->
        leftString == rightString
    (DependentArgumentDependency leftIdentity,
      DependentArgumentDependency rightIdentity) ->
        nameIdentityComparable leftIdentity && leftIdentity == rightIdentity
    _ -> False

nameIdentityComparable :: DependentArgumentIdentity -> Bool
nameIdentityComparable identity = case identity of
  FixedIdentifierNameIdentity names -> canonicalResultComparable names
  SourceIdentifierNameIdentity _ -> True
  OpaqueIdentifierNameIdentity -> False

-- | Semantic provenance retained after existential Atlas witnesses have been
-- erased. Evaluation modules inspect this structure and derive its canonical
-- result directly; preferred presentations belong to @val@ and are not stored
-- on ordinary evaluated values.
data ValueSemantics
  = NeverSemantics
  | OptionalAbsentSemantics
  | OptionalPresentSemantics ValueSemantics
  | BooleanSemantics DatraBoolean
  | PrimitiveTypeSemantics PrimitiveType
  | FunctionSemantics
      ValueSemantics
      ValueSemantics
      (Maybe FunctionSource)
      (Maybe [(IdentifierExpression Expression, [DeclarationModifier], ValueSemantics)])
  | FunctionBodySemantics FunctionSource
  | ExpressionBlockSemantics
      ExpressionBlock
      (Maybe [(IdentifierExpression Expression, [DeclarationModifier], ValueSemantics)])
  | UnresolvedExpressionBlockSemantics
  | ExpressionBlockTypeSemantics
  | DeclarationExpressionSemantics (DependentDeclaration Expression Expression)
  | DeclarationExpressionTypeSemantics
  | NativeDependentDeclarationBranchSemantics
      NativeDeclarationHook
      [Either NonEmptyDatraString Natural]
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
  | IntegerLimitRangeSemantics Integer IntegerRangeEndpoint
  | IntegerTypeSemantics
  | EitherSemantics ValueSemantics ValueSemantics
  | SkipSemantics ValueSemantics
  | RangeConcatenationSemantics [Range.SuperEllipsisRangeDescription]
  | ConcatenationSemantics [ValueSemantics]
  | NonEmptyStringSemantics NonEmptyDatraString
  | StringFederationSemantics StringLang
  | StringTemplateSemantics [Either NonEmptyDatraString ValueSemantics]
  | IdentifierExpressionSemantics NonEmptyDatraString
  | IdentifierFederationSemantics NonEmptyStringLang
  | ListSemantics ValueSemantics
  | StreamSemantics ValueSemantics
  | DependentArgumentTypeSemantics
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
  | CanonicalPrimitiveType PrimitiveType
  | CanonicalFunction
      CanonicalResult
      CanonicalResult
      (Maybe FunctionSource)
      (Maybe [(IdentifierExpression Expression, [DeclarationModifier], CanonicalResult)])
  | CanonicalFunctionBody FunctionSource
  | CanonicalExpressionBlock
      ExpressionBlock
      (Maybe [(IdentifierExpression Expression, [DeclarationModifier], CanonicalResult)])
  | CanonicalUnresolvedExpressionBlock
  | CanonicalExpressionBlockType
  | CanonicalDeclarationExpression (DependentDeclaration Expression Expression)
  | CanonicalDeclarationExpressionType
  | CanonicalNativeDependentDeclarationBranch
      NativeDeclarationHook
      [Either NonEmptyDatraString Natural]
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
  | CanonicalIntegerLimitRange Integer IntegerRangeEndpoint
  | CanonicalIntegerType
  | CanonicalEither CanonicalResult CanonicalResult
  | CanonicalSkip CanonicalResult
  | CanonicalRangeConcatenation [Range.SuperEllipsisRangeDescription]
  | CanonicalConcatenation [CanonicalResult]
  | CanonicalNonEmptyString NonEmptyDatraString
  | CanonicalStringFederation StringLang
  | CanonicalStringTemplate [Either NonEmptyDatraString CanonicalResult]
  | CanonicalIdentifierExpression NonEmptyDatraString
  | CanonicalIdentifierFederation NonEmptyStringLang
  | CanonicalList CanonicalResult
  | CanonicalStream CanonicalResult
  | CanonicalSimpleIdentifierType
      { canonicalIdentifierString :: String
      , canonicalSimpleIdentifierTypeAnnotation :: CanonicalResult
      }
  | CanonicalDependentArgumentType
      DependentArgumentIdentity CanonicalResult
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

-- | Equality used as evidence must hold through composite values as well.
-- A canonical descriptor for an opaque rule carries no equality proof.
canonicalResultsProveEqual :: CanonicalResult -> CanonicalResult -> Bool
canonicalResultsProveEqual left right = canonicalResultComparable left && left == right

decideCanonicalEquality :: CanonicalResult -> CanonicalResult -> Decision ()
decideCanonicalEquality left right
  | not (canonicalResultComparable left && canonicalResultComparable right) = DecisionUndecidable
  | left == right = DecisionProved ()
  | otherwise = DecisionRefuted

canonicalResultComparable :: CanonicalResult -> Bool
canonicalResultComparable value = case value of
  CanonicalOptionalPresent present -> comparable present
  CanonicalFunction domain codomain source inputs ->
    comparable domain
      && comparable codomain
      && maybe True functionSourceHasEqualityEvidence source
      && maybe False (all (\(_, _, payload) -> comparable payload)) inputs
  CanonicalFunctionBody source -> functionSourceHasEqualityEvidence source
  CanonicalExpressionBlock _ inputs -> maybe False (all (\(_, _, payload) -> comparable payload)) inputs
  CanonicalUnresolvedExpressionBlock -> False
  CanonicalNativeDependentDeclarationBranch _ _ captures ->
    all (\(_, schema, bound) -> comparable schema && comparable bound) captures
  CanonicalEither left right -> comparable left && comparable right
  CanonicalSkip payload -> comparable payload
  CanonicalConcatenation members -> all comparable members
  CanonicalStringTemplate segments -> all (either (const True) comparable) segments
  CanonicalList element -> comparable element
  CanonicalStream element -> comparable element
  CanonicalSimpleIdentifierType _ annotation -> comparable annotation
  CanonicalDependentArgumentType identity underlying ->
    nameIdentityComparable identity && comparable underlying
  CanonicalAssignment _ annotation given -> comparable annotation && comparable given
  CanonicalCoalization operand -> comparable operand
  CanonicalMap _ members -> all comparable members
  CanonicalArgumentativeMap _ members -> all comparable members
  CanonicalSpecification source target -> comparable source && comparable target
  _ -> True
  where
    comparable = canonicalResultComparable

canonicalResult :: ValueSemantics -> CanonicalResult
canonicalResult semantics =
  case semantics of
    NeverSemantics -> CanonicalNever
    OptionalAbsentSemantics -> CanonicalOptionalAbsent
    OptionalPresentSemantics underlying ->
      CanonicalOptionalPresent (recur underlying)
    BooleanSemantics flag -> CanonicalBoolean flag
    PrimitiveTypeSemantics kind -> CanonicalPrimitiveType kind
    FunctionSemantics input output body inputs ->
      CanonicalFunction
        (recur input)
        (recur output)
        body
        (map (\(name, modifiers, payload) -> (name, modifiers, recur payload)) <$> inputs)
    FunctionBodySemantics source -> CanonicalFunctionBody source
    ExpressionBlockSemantics block inputs ->
      CanonicalExpressionBlock block
        (map (\(name, modifiers, payload) -> (name, modifiers, recur payload)) <$> inputs)
    UnresolvedExpressionBlockSemantics -> CanonicalUnresolvedExpressionBlock
    ExpressionBlockTypeSemantics -> CanonicalExpressionBlockType
    DeclarationExpressionSemantics declaration -> CanonicalDeclarationExpression declaration
    DeclarationExpressionTypeSemantics -> CanonicalDeclarationExpressionType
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
    NonEmptyStringSemantics text -> CanonicalNonEmptyString text
    StringFederationSemantics lang -> CanonicalStringFederation lang
    StringTemplateSemantics segments ->
      CanonicalStringTemplate (map (fmap recur) segments)
    IdentifierExpressionSemantics identifier ->
      CanonicalIdentifierExpression identifier
    IdentifierFederationSemantics lang ->
      CanonicalIdentifierFederation lang
    ListSemantics element -> CanonicalList (recur element)
    StreamSemantics element -> CanonicalStream (recur element)
    DependentArgumentTypeSemantics dependency underlying isTotal ->
      let underlyingResult = recur underlying
      in case dependency of
        SimpleIdentifierDependency identifierString
          | isTotal ->
              CanonicalAssignment
                identifierString underlyingResult underlyingResult
          | otherwise ->
              CanonicalSimpleIdentifierType identifierString underlyingResult
        DependentArgumentDependency identity ->
          CanonicalDependentArgumentType identity underlyingResult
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
      | canonicalResultsProveEqual typeAnnotation missing ->
          Just (CanonicalEither
            (CanonicalAssignment
              identifierString
              typeAnnotation
              (optionalAssignmentValue identifierString source))
            missing)
    CanonicalAssignment identifierString typeAnnotation _
      | canonicalResultsProveEqual typeAnnotation missing ->
          Just (CanonicalEither
            (CanonicalAssignment
              identifierString
              typeAnnotation
              (optionalAssignmentValue identifierString source))
            missing)
    _ -> Nothing
optionalAssignment _ _ = Nothing

optionalAssignmentValue
  :: String
  -> CanonicalResult
  -> CanonicalResult
optionalAssignmentValue identifierString source =
  case source of
    CanonicalAssignment sourceString _ givenValue
      | sourceString == identifierString -> givenValue
    CanonicalEither
        (CanonicalAssignment sourceString sourceType givenValue)
        sourceMissing
      | sourceString == identifierString
      , sourceType == sourceMissing -> givenValue
    _ -> source
