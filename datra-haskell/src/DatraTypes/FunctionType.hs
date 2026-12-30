{-# LANGUAGE DeriveTraversable #-}
{-# LANGUAGE PatternSynonyms #-}

-- | Function-type and generic normalization independent of concrete parsing.
module DatraTypes.FunctionType
  ( GenericBinderTag
  , GenericBinderIndex
  , GenericBinder (..)
  , genericBinders
  , PreparedFunctionDomainKind (..)
  , PreparedFunctionDomainMember (..)
  , PreparedFunctionDomain (..)
  , functionTypeIdentifiers
  , prepareFunctionDomain
  ) where

import DatraLanguage.AST
import DatraLanguage.Scoping (genericBinders)
import DatraLanguage.SlotIndex (SlotIndex)

-- | Container behavior retained while generic binders become real leading
-- domain members. Both parenthesized Atlas maps and semicolon map sequences
-- use the ordered path; argumentative maps retain their name-matching boundary.
data PreparedFunctionDomainKind
  = PreparedOrderedFunctionDomain
  | PreparedArgumentFunctionDomain
  | PreparedConcatenatedFunctionDomain
  | PreparedScalarFunctionDomain
  deriving (Eq, Show)

data PreparedFunctionDomainMember generic
  = PreparedGenericFunctionDomainMember generic
  | PreparedOrdinaryFunctionDomainMember Expression
  deriving (Eq, Show, Functor, Foldable, Traversable)

data PreparedFunctionDomain generic = PreparedFunctionDomain
  { preparedFunctionDomainKind :: PreparedFunctionDomainKind
  , preparedFunctionDomainMembers :: [PreparedFunctionDomainMember generic]
  }
  deriving (Eq, Show, Functor, Foldable, Traversable)

data GenericBinderTag

type GenericBinderIndex = SlotIndex GenericBinderTag

-- | An entry in one prepared function domain. Its position associates
-- argument evidence with this telescope during preparation and invocation.
data GenericBinder names = GenericBinder
  { genericBinderPosition :: !GenericBinderIndex
  , genericBinderArgument :: GenericArgument Expression
  , genericBinderNames :: names
  }
  deriving (Eq, Ord, Show)

-- Identifier declarations buried in a domain combinator still contribute to
-- that function type's completed scope. Return the head expression separately
-- from its enclosing declaration so callers evaluate only the head via
-- 'evaluateIdentifierHead' without prematurely forcing the annotation.
functionTypeIdentifiers :: Expression -> [(Expression, Expression)]
functionTypeIdentifiers expressionValue =
  case expressionValue of
    FunctionTypeExpression {} -> []
    DeclarationExpression declaration
      | Just (headExpr, _) <- unmodifiedDeclaration declaration ->
          [(headExpr, expressionValue)]
    OptionalType value -> functionTypeIdentifiers value
    EitherType left right -> both left right
    AtlasMap entries -> entriesOf entries
    ArgumentativeMap entries -> entriesOf entries
    MapConcatenation left right -> both left right
    MapSpecification _ target -> functionTypeIdentifiers target
    Overload defaults supplied -> both defaults supplied
    SafeOverload defaults supplied -> both defaults supplied
    _ -> []
  where
    entriesOf = concatMap functionTypeIdentifiers
    both left right =
      functionTypeIdentifiers left <> functionTypeIdentifiers right

-- | Promote bare generic introductions into the leading telescope prefix while
-- preserving inline 'GenericIntroductionExpression' AST nodes untouched inside
-- ordinary domain annotations.
prepareFunctionDomain
  :: [GenericBinder names]
  -> Expression
  -> PreparedFunctionDomain (GenericBinder names)
prepareFunctionDomain generics domain =
  PreparedFunctionDomain kind
    (map PreparedGenericFunctionDomainMember generics
      <> map PreparedOrdinaryFunctionDomainMember suffix)
  where
    (kind, suffix) = layout domain
    layout expressionValue =
      case expressionValue of
        AtlasMap entries -> (PreparedOrderedFunctionDomain, ordinaryEntries entries)
        ArgumentativeMap entries -> (PreparedArgumentFunctionDomain, ordinaryEntries entries)
        MapConcatenation left right ->
          ( PreparedConcatenatedFunctionDomain
          , ordinaryEntries (concatenationSegments left <> concatenationSegments right)
          )
        _ -> (PreparedScalarFunctionDomain, ordinaryEntries [expressionValue])
    concatenationSegments (MapConcatenation left right) =
      concatenationSegments left <> concatenationSegments right
    concatenationSegments expr = [expr]
    ordinaryEntries = filter (not . bareIntroduction)
    bareIntroduction expressionValue = case expressionValue of
      GenericIntroductionExpression introduction ->
        any ((== introduction) . genericBinderArgument) generics
      _ -> False



