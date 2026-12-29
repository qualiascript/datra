{-# LANGUAGE DeriveTraversable #-}
{-# LANGUAGE PatternSynonyms #-}

-- | Function-type and generic normalization independent of concrete parsing.
module DatraTypes.FunctionType
  ( GenericBinderTag
  , GenericBinderIndex
  , GenericOptionality (..)
  , GenericBinder (..)
  , genericBinders
  , PreparedFunctionDomainKind (..)
  , PreparedFunctionDomainMember (..)
  , PreparedFunctionDomain (..)
  , functionTypeIdentifiers
  , prepareFunctionDomain
  , forwardGenericBoundReference
  ) where

import Data.Foldable (asum)
import DatraLanguage.AST
import DatraLanguage.Scoping (domainGenericStaticNames)
import DatraLanguage.SlotIndex (SlotIndex)

-- | Container behavior retained while generic binders become real leading
-- domain members. Both parenthesized Atlas maps and semicolon map sequences
-- use the ordered path; argumentative maps retain their name-matching boundary.
data PreparedFunctionDomainKind
  = PreparedOrderedFunctionDomain
  | PreparedArgumentFunctionDomain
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

-- | Semantic optionality of a generic binder, determined once from
-- 'EvaluatedIdentifierHead' rather than inspecting AST 'OptionalType'.
data GenericOptionality
  = GenericRequired
  | GenericOptional
  deriving (Eq, Ord, Show)

-- | An entry in one prepared function domain. Its position associates
-- argument evidence with this telescope during preparation and invocation.
data GenericBinder names = GenericBinder
  { genericBinderPosition :: !GenericBinderIndex
  , genericBinderArgument :: GenericArgument Expression
  , genericBinderOptionality :: !GenericOptionality
  , genericBinderNames :: names
  }
  deriving (Eq, Ord, Show)

-- | The written domain is the sole source of generic introductions.
-- Nested functions establish a new owner for their domains.
genericBinders :: Expression -> [GenericArgument Expression]
genericBinders = introductions
  where
    introductions expressionValue = case expressionValue of
      FunctionTypeExpression {} -> []
      GenericIntroductionExpression introduction -> [introduction]
      _ -> concatMap introductions (expressionChildren expressionValue)

-- Identifier declarations buried in a domain combinator still contribute to
-- that function type's completed scope. Return the head expression separately
-- from its enclosing declaration so callers evaluate only the head via
-- 'evaluateIdentifierHead' without prematurely forcing the annotation.
functionTypeIdentifiers :: Expression -> [(Expression, Expression)]
functionTypeIdentifiers expressionValue =
  case expressionValue of
    FunctionTypeExpression {} -> []
    DeclarationExpression declaration
      | null (dependentDeclarationModifierApplications declaration) ->
          [(dependentDeclarationHead declaration, expressionValue)]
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

-- | Keep bare introductions in the telescope. A marker within an ordinary
-- annotation also introduces a binder, and the enclosing ordinary slot uses
-- that binder's lexical witness as its annotation.
prepareFunctionDomain
  :: (names -> SimpleIdentifierString)
  -> [GenericBinder names]
  -> Expression
  -> PreparedFunctionDomain (GenericBinder names)
prepareFunctionDomain representative generics domain =
  PreparedFunctionDomain kind
    (map PreparedGenericFunctionDomainMember generics
      <> map (PreparedOrdinaryFunctionDomainMember . lowerIntroduction) suffix)
  where
    (kind, suffix) = layout domain
    layout expressionValue =
      case expressionValue of
        AtlasMap entries -> (PreparedOrderedFunctionDomain, ordinaryEntries entries)
        ArgumentativeMap entries -> (PreparedArgumentFunctionDomain, ordinaryEntries entries)
        _ -> (PreparedScalarFunctionDomain, ordinaryEntries [expressionValue])
    ordinaryEntries = filter (not . bareIntroduction)
    bareIntroduction expressionValue = case expressionValue of
      GenericIntroductionExpression introduction ->
        any ((== introduction) . genericBinderArgument) generics
      _ -> False
    lowerIntroduction expressionValue | null generics = expressionValue
    lowerIntroduction expressionValue = case expressionValue of
      FunctionTypeExpression {} -> expressionValue
      GenericIntroductionExpression introduction ->
        case [ name
             | binder <- generics
             , genericBinderArgument binder == introduction
             , let name = representative (genericBinderNames binder) ] of
          name : _ -> IdentifierReference name
          [] -> expressionValue
      _ -> mapExpressionChildren lowerIntroduction expressionValue

-- | Find the first self or forward reference in an ordered generic telescope.
-- Earlier binders are available lexically; an occurrence of the current or a
-- later local name is an invalid forward dependency rather than an ambient
-- lookup.
forwardGenericBoundReference
  :: (names -> SimpleIdentifierString)
  -> (names -> SimpleIdentifierString -> Bool)
  -> [GenericBinder names]
  -> Maybe (SimpleIdentifierString, SimpleIdentifierString)
forwardGenericBoundReference representative accepts = go
  where
    go [] = Nothing
    go remaining@(binder : later) =
      case genericArgumentBound (genericBinderArgument binder) >>= firstMatchingReference unavailable of
        Just referenced -> Just (owner, referenced)
        Nothing -> go later
      where
        owner = representative (genericBinderNames binder)
        unavailable name = any (\entry -> accepts (genericBinderNames entry) name) remaining
    firstMatchingReference unavailable expressionValue =
      case expressionValue of
        IdentifierReference name
          | unavailable name -> Just name
        FunctionTypeExpression domain codomain ->
          let nested = domainGenericStaticNames domain
              visible name = name `notElem` nested && unavailable name
          in asum (map (firstMatchingReference visible) [domain, codomain])
        _ -> asum
          (map (firstMatchingReference unavailable)
            (expressionChildren expressionValue))



