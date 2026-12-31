-- | Source-independent semantic identity.
--
-- Runtime representations may retain evaluators, maps, and source provenance;
-- this module deliberately contains none of those.  It is the stable meaning
-- used by equality and specification. Source presentation is carried
-- separately by evaluated values.
module Evaluation.Value.Semantics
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
  , IntegerLimit (..)
  , RangeDirection (..)
  , IntegerRangeEndpoint (..)
  , IntegerRangeDescription (..)
  , SlotNameRequirement (..)
  , PrimitiveFunctionBodyKind (..)
  , FunctionBodyIdentity
  , makeClosedBlockBody
  , makePrimitiveFunctionBodyIdentity
  , opaqueFunctionBodyIdentity
  , functionBodyClosedBlock
  , functionBodyHasEqualityEvidence
  , DynamicScopeLabel (..)
  , DeclarationOccurrenceTag
  , DeclarationOccurrence (..)
  , occurrenceScopeLabel
  , SymbolicTermF (..)
  , canonicalLessThanTerm
  , canonicalLessOrEqualTerm
  , canonicalGreaterThanTerm
  , canonicalGreaterOrEqualTerm
  , canonicalNotEqualTerm
  , negateSymbolicTerm
  , ValueSemantics (..)
  , semanticsProveEqual
  , decideSemanticEquality
  ) where

import DatraTypes.EvaluationIdentity (EvaluationIdentity)
import DatraTypes.ExpressionBlock (ExpressionBlock)
import DatraTypes.NativeDeclarationHook (NativeDeclarationHook)
import DatraTypes.Strings.Internal.Lang
  ( NonEmptyStringLang
  , StringLang
  )
import DatraTypes.Strings.Internal.Text (NonEmptyDatraString)
import DatraLanguage.AST
  ( DeclarationModifier
  , DependentDeclaration
  , Expression
  , normalizeExpression
  )
import DatraLanguage.SlotIndex
  ( SlotIndex
  , nextSlot
  , slotFromNatural
  , slotOffset
  , zeroSlot
  )
import BooleanType (DatraBoolean)
import Data.Foldable (toList)
import DatraOrdinal (Ordinal)
import Evaluation.DatraType (IntegerRangeKind, PrimitiveType)
import Evaluation.Specification.Decision (Decision (..))
import IntegerRange qualified
import NaturalRange qualified
import Numeric.Natural (Natural)
import SuperEllipsisRange qualified as Range

-- | Page count of an Atlas map (0 = empty @()@, 1 = single-page / coalized,
-- 2 = flat map, 3+ = nested map), kept type-distinct from element counts.
data AtlasPageCountTag
type AtlasPageCount = SlotIndex AtlasPageCountTag

emptyAtlasPages :: AtlasPageCount
emptyAtlasPages = zeroSlot

singleAtlasPage :: AtlasPageCount
singleAtlasPage = nextSlot zeroSlot

flatAtlasPages :: AtlasPageCount
flatAtlasPages = nextSlot singleAtlasPage

nestAtlasPages :: AtlasPageCount -> AtlasPageCount
nestAtlasPages pages
  | pages <= singleAtlasPage = flatAtlasPages
  | otherwise = nextSlot pages

isEmptyPages :: AtlasPageCount -> Bool
isEmptyPages = (== emptyAtlasPages)

isFlatAtlasPages :: AtlasPageCount -> Bool
isFlatAtlasPages = (== flatAtlasPages)

atlasPageCount :: AtlasPageCount -> Natural
atlasPageCount = slotOffset

-- | Zero-based super-ellipsis formulation level: @dotFormulationLevel@ (0) is
-- @Dot@, @naturalFormulationLevel@ (1) is @Ellipsis@.
data FormulationLevelTag
type FormulationLevel = SlotIndex FormulationLevelTag

dotFormulationLevel :: FormulationLevel
dotFormulationLevel = zeroSlot

naturalFormulationLevel :: FormulationLevel
naturalFormulationLevel = nextSlot zeroSlot

isNaturalFormulationLevel :: FormulationLevel -> Bool
isNaturalFormulationLevel = (== naturalFormulationLevel)

formulationLevelFromNatural :: Natural -> FormulationLevel
formulationLevelFromNatural = slotFromNatural

formulationLevelNumber :: FormulationLevel -> Natural
formulationLevelNumber = slotOffset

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

data SlotNameRequirement
  = RequiredSlotName
  | OptionalSlotName
  deriving (Eq, Ord, Show)

-- | Shared identity for primitive function bodies and their primitive
-- insertion proofs.
data PrimitiveFunctionBodyKind
  = DeclarationModifierBody DeclarationModifier
  | ParseNaturalBody
  | IntegerRangeBody IntegerRangeKind
  deriving (Eq, Ord, Show)

-- | Opaque structural equality identity for concrete function values.
data FunctionBodyIdentity
  = ClosedBlockBody Expression ExpressionBlock
  | PrimitiveBody PrimitiveFunctionBodyKind
  | OpaqueBody
  deriving (Eq, Ord, Show)

makeClosedBlockBody :: Expression -> ExpressionBlock -> FunctionBodyIdentity
makeClosedBlockBody signature =
  ClosedBlockBody (normalizeExpression signature)

makePrimitiveFunctionBodyIdentity :: PrimitiveFunctionBodyKind -> FunctionBodyIdentity
makePrimitiveFunctionBodyIdentity = PrimitiveBody

opaqueFunctionBodyIdentity :: FunctionBodyIdentity
opaqueFunctionBodyIdentity = OpaqueBody

functionBodyClosedBlock :: FunctionBodyIdentity -> Maybe (Expression, ExpressionBlock)
functionBodyClosedBlock body = case body of
  ClosedBlockBody signature block -> Just (signature, block)
  _ -> Nothing

functionBodyHasEqualityEvidence :: FunctionBodyIdentity -> Bool
functionBodyHasEqualityEvidence = (/= OpaqueBody)

newtype DynamicScopeLabel = DynamicScopeLabel EvaluationIdentity
  deriving (Eq, Ord, Show)

data DeclarationOccurrenceTag

-- | A slot allocated in the owner's lexical activation.
data DeclarationOccurrence =
  DeclarationOccurrence DynamicScopeLabel (SlotIndex DeclarationOccurrenceTag)
  deriving (Eq, Ord, Show)

occurrenceScopeLabel :: DeclarationOccurrence -> DynamicScopeLabel
occurrenceScopeLabel (DeclarationOccurrence label _) = label

-- | Single unified occurrence-resolved symbolic term and condition provenance,
-- parameterized by constant payload so 'Evaluation.Value.Types' uses
-- @SymbolicTermF InterpretedValue@ and 'ValueSemantics' reuses
-- @SymbolicTermF ValueSemantics@ with zero duplicated AST types.
--
-- Comparisons canonicalize @>@ -> @<@, @>=@ -> @<=@, and @/=@ -> @not =@.
-- 'SymbolicAnd' (@&&_sc@) and 'SymbolicOr' (@||_sc@) carry ordered
-- short-circuit semantics where De Morgan's laws hold identically.
data SymbolicTermF val
  = SymbolicOccurrence !DeclarationOccurrence
  | SymbolicConstant !val
  | SymbolicNegate !(SymbolicTermF val)
  | SymbolicAdd !(SymbolicTermF val) !(SymbolicTermF val)
  | SymbolicSub !(SymbolicTermF val) !(SymbolicTermF val)
  | SymbolicMul !(SymbolicTermF val) !(SymbolicTermF val)
  | SymbolicSubfederation !(SymbolicTermF val) !val
  | SymbolicEqual !(SymbolicTermF val) !(SymbolicTermF val)
  | SymbolicLessThan !(SymbolicTermF val) !(SymbolicTermF val)
  | SymbolicLessOrEqual !(SymbolicTermF val) !(SymbolicTermF val)
  | SymbolicNot !(SymbolicTermF val)
  | SymbolicAnd !(SymbolicTermF val) !(SymbolicTermF val)
  | SymbolicOr !(SymbolicTermF val) !(SymbolicTermF val)
  | SymbolicIf !(SymbolicTermF val) !(SymbolicTermF val) !(SymbolicTermF val)
  | SymbolicAccess !(SymbolicTermF val) !(SymbolicTermF val)
  | SymbolicApplication !(SymbolicTermF val) !(SymbolicTermF val)
  deriving (Eq, Show, Functor, Foldable, Traversable)

canonicalLessThanTerm :: SymbolicTermF val -> SymbolicTermF val -> SymbolicTermF val
canonicalLessThanTerm = SymbolicLessThan

canonicalLessOrEqualTerm :: SymbolicTermF val -> SymbolicTermF val -> SymbolicTermF val
canonicalLessOrEqualTerm = SymbolicLessOrEqual

canonicalGreaterThanTerm :: SymbolicTermF val -> SymbolicTermF val -> SymbolicTermF val
canonicalGreaterThanTerm left right = SymbolicLessThan right left

canonicalGreaterOrEqualTerm :: SymbolicTermF val -> SymbolicTermF val -> SymbolicTermF val
canonicalGreaterOrEqualTerm left right = SymbolicLessOrEqual right left

canonicalNotEqualTerm :: SymbolicTermF val -> SymbolicTermF val -> SymbolicTermF val
canonicalNotEqualTerm left right = SymbolicNot (SymbolicEqual left right)

-- | Negate a boolean symbolic term, pushing negation inward via exact
-- short-circuit De Morgan laws and canonical comparison dualities.
negateSymbolicTerm :: SymbolicTermF val -> SymbolicTermF val
negateSymbolicTerm term = case term of
  SymbolicNot inner -> inner
  SymbolicLessThan a b -> SymbolicLessOrEqual b a
  SymbolicLessOrEqual a b -> SymbolicLessThan b a
  SymbolicAnd a b -> SymbolicOr (negateSymbolicTerm a) (negateSymbolicTerm b)
  SymbolicOr a b -> SymbolicAnd (negateSymbolicTerm a) (negateSymbolicTerm b)
  other -> SymbolicNot other

-- | Source-independent semantic identity retained after existential Atlas
-- witnesses have been erased. Used directly by equality and specification;
-- source presentation is carried separately by 'Evaluation.Presentation'.
data ValueSemantics
  = NeverSemantics
  | NothingSemantics
  | JustSemantics ValueSemantics
  | BooleanSemantics DatraBoolean
  | InhabitantSemantics !(SymbolicTermF ValueSemantics)
  | PrimitiveTypeSemantics PrimitiveType
  | FunctionSemantics
      ValueSemantics
      ValueSemantics
      (Either Expression FunctionBodyIdentity)
      (Maybe [(Either NonEmptyStringLang Expression, [DeclarationModifier], ValueSemantics)])
  | FunctionBodySemantics PrimitiveFunctionBodyKind
  | ExpressionBlockSemantics
      ExpressionBlock
      (Maybe [(Either NonEmptyStringLang Expression, [DeclarationModifier], ValueSemantics)])
  | UnresolvedExpressionBlockSemantics
  | ExpressionBlockTypeSemantics
  | DeclarationExpressionSemantics (DependentDeclaration Expression)
  | DeclarationExpressionTypeSemantics
  | NativeDependentDeclarationBranchSemantics
      NativeDeclarationHook
      [Either NonEmptyDatraString Natural]
      [(Maybe NonEmptyStringLang, ValueSemantics, ValueSemantics)]
  | ExplicitSemantics FormulationLevel Ordinal
  | IntegerSemantics Integer
  | IntegerLimitSemantics IntegerLimit
  | FormulationSemantics FormulationLevel
  | RangeSemantics Range.SuperEllipsisRangeDescription
  | NaturalRangeSemantics Natural NaturalRange.NaturalRangeTarget
  | ValuedNaturalRangeSemantics Natural NaturalRange.NaturalRangeTarget
  | NaturalTypeSemantics
  | IntegerRangeSemantics Integer IntegerRange.IntegerRangeTarget
  | ValuedIntegerRangeSemantics Integer IntegerRange.IntegerRangeTarget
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
  | DependentDeclarationSemantics
      !SlotNameRequirement
      !ValueSemantics
      !(Maybe ValueSemantics)
      !ValueSemantics
      !(Maybe ValueSemantics)
      !(Maybe ValueSemantics)
  | CoalizationSemantics ValueSemantics
  | MapSemantics AtlasPageCount [ValueSemantics]
  | ArgumentativeMapSemantics Bool [ValueSemantics]
  | SpecificationSemantics ValueSemantics ValueSemantics
  deriving (Eq, Show)

-- | Equality used as evidence must hold through composite values as well.
-- An opaque body carries no equality proof.
semanticsProveEqual :: ValueSemantics -> ValueSemantics -> Bool
semanticsProveEqual left right = semanticsComparable left && left == right

decideSemanticEquality :: ValueSemantics -> ValueSemantics -> Decision ()
decideSemanticEquality left right
  | not (semanticsComparable left && semanticsComparable right) = DecisionUndecidable
  | left == right = DecisionProved ()
  | semanticsContainsInhabitant left || semanticsContainsInhabitant right = DecisionUndecidable
  | otherwise = DecisionRefuted

semanticsContainsInhabitant :: ValueSemantics -> Bool
semanticsContainsInhabitant value = case value of
  InhabitantSemantics _ -> True
  JustSemantics present -> semanticsContainsInhabitant present
  EitherSemantics left right ->
    semanticsContainsInhabitant left || semanticsContainsInhabitant right
  SkipSemantics payload -> semanticsContainsInhabitant payload
  ConcatenationSemantics members -> any semanticsContainsInhabitant members
  StringTemplateSemantics segments -> any (either (const False) semanticsContainsInhabitant) segments
  ListSemantics element -> semanticsContainsInhabitant element
  StreamSemantics element -> semanticsContainsInhabitant element
  DependentDeclarationSemantics _ headSem headDep bodySem bodyDep assigned ->
    semanticsContainsInhabitant headSem
      || maybe False semanticsContainsInhabitant headDep
      || semanticsContainsInhabitant bodySem
      || maybe False semanticsContainsInhabitant bodyDep
      || maybe False semanticsContainsInhabitant assigned
  CoalizationSemantics operand -> semanticsContainsInhabitant operand
  MapSemantics _ members -> any semanticsContainsInhabitant members
  ArgumentativeMapSemantics _ members -> any semanticsContainsInhabitant members
  SpecificationSemantics source target ->
    semanticsContainsInhabitant source || semanticsContainsInhabitant target
  _ -> False

semanticsComparable :: ValueSemantics -> Bool
semanticsComparable value = case value of
  InhabitantSemantics term -> all comparable (toList term)
  JustSemantics present -> comparable present
  FunctionSemantics domain codomain identity inputs ->
    comparable domain
      && comparable codomain
      && either (const True) functionBodyHasEqualityEvidence identity
      && maybe False (all (\(_, _, payload) -> comparable payload)) inputs
  FunctionBodySemantics _ -> True
  ExpressionBlockSemantics _ inputs -> maybe False (all (\(_, _, payload) -> comparable payload)) inputs
  UnresolvedExpressionBlockSemantics -> False
  NativeDependentDeclarationBranchSemantics _ _ captures ->
    all (\(_, schema, bound) -> comparable schema && comparable bound) captures
  EitherSemantics left right -> comparable left && comparable right
  SkipSemantics payload -> comparable payload
  ConcatenationSemantics members -> all comparable members
  StringTemplateSemantics segments -> all (either (const True) comparable) segments
  ListSemantics element -> comparable element
  StreamSemantics element -> comparable element
  DependentDeclarationSemantics _ headSem headDep bodySem bodyDep assigned ->
    comparable headSem
      && maybe True comparable headDep
      && comparable bodySem
      && maybe True comparable bodyDep
      && maybe True comparable assigned
  CoalizationSemantics operand -> comparable operand
  MapSemantics _ members -> all comparable members
  ArgumentativeMapSemantics _ members -> all comparable members
  SpecificationSemantics source target -> comparable source && comparable target
  _ -> True
  where
    comparable = semanticsComparable
