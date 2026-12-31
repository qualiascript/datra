-- | Pure, @EvalM@-free, @Scope@-free open-frame binding analysis and shared
-- opaque local-shadowing state.
--
-- Models a freshly introduced lexical frame ('OpenFrame') — layered evaluated
-- 'BinderName' capture slots above contextual roles ('ContextualIt' /
-- 'ContextualThis') — on top of an arbitrary enclosing scope. Because no
-- declaration in an outer scope can reference freshly introduced bindings,
-- dependence and target resolution run strictly over the expression AST and
-- 'DatraLanguage.Scoping' without ever touching 'Scope' or 'EvalM'.
module Evaluation.Scope.OpenFrame
  ( -- * Shared opaque local shadowing state (also consumed by 'Evaluation.Closure')
    LocalBindings
  , blockEntryLocalBindings
  , LocalShadow
  , emptyLocalShadow
  , pushLocalBindings
  , pushLocalStaticNames
  , pushLocalContextual
  , enterChildLocalShadow
  , localContextualDepth
  , isLocalDeclHead
  , decideLocalShadow
  , staticLookupIdentifier
    -- * Pure open-frame dependency and target resolution
  , OpenFrame
  , contextualOpenFrame
  , captureOpenFrame
  , resolveOpenFrameIdentifier
  , decideOpenFrameDependency
  ) where

import Control.Monad (join)
import Data.Functor.Const (Const (..))
import Data.List (find)
import Data.List.NonEmpty qualified as NonEmpty
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (isJust)
import Data.Set (Set)
import Data.Set qualified as Set
import DatraLanguage.AST
  ( Expression (..)
  , SimpleIdentifierString (SimpleIdentifierString, simpleIdentifierNonEmpty)
  , normalizeExpression
  , staticStringTemplate
  )
import DatraLanguage.ContextualDeclaration
  ( ContextualAccessArgument (..)
  , ContextualDepth
  , ContextualRole (ContextualIt)
  , contextualAccessRole
  , contextualRoleForIdentifier
  , contextualSurfaceRoleForIdentifier
  )
import DatraLanguage.Scoping
  ( ChildScope (..)
  , nonStaticIdentifierBranches
  , staticIdentifierNames
  , traverseScopedExpressionChildren
  )
import DatraLanguage.SlotIndex (nextSlot, zeroSlot)
import DatraTypes
  ( BinderName
  , Decision (..)
  , NonEmptyStringLang
  , binderNameMatchesReference
  , decideAny
  , decisionNotRefuted
  , decisionProved
  )
import DatraTypes.Scope (BlockEntry, foldBlockEntry)
import DatraTypes.Strings qualified as Strings
import Evaluation.Scope (declarationBranchSkeletonLang)

--------------------------------------------------------------------------------
-- Shared opaque local-shadowing state
--------------------------------------------------------------------------------

-- | Pre-compiled local bindings introduced inside an expression/block
-- traversal: exact static names, unevaluated template/dynamic skeletons (each
-- compiled once into a 'Strings.StringLang'), and normalized written heads for
-- distinguishing local template-rule branch applications from ambient ones.
data LocalBindings = LocalBindings
  { localStaticLang :: !Strings.StringLang
  , localSkeletonLang :: !Strings.StringLang
  , localDeclHeads :: !(Set Expression)
  }

instance Semigroup LocalBindings where
  LocalBindings s1 d1 h1 <> LocalBindings s2 d2 h2 =
    LocalBindings (Strings.langUnion [s1, s2]) (Strings.langUnion [d1, d2]) (Set.union h1 h2)

instance Monoid LocalBindings where
  mempty = LocalBindings Strings.langEmpty Strings.langEmpty Set.empty

headLocalBindings :: Expression -> LocalBindings
headLocalBindings headExpr = LocalBindings
  { localStaticLang = Strings.langUnion
      (map (Strings.langLiteral . simpleIdentifierNonEmpty) (staticIdentifierNames headExpr))
  , localSkeletonLang = Strings.langUnion
      (map (declarationBranchSkeletonLang . NonEmpty.toList) (nonStaticIdentifierBranches headExpr))
  , localDeclHeads = Set.singleton (normalizeExpression headExpr)
  }

blockEntryLocalBindings :: BlockEntry Expression -> LocalBindings
blockEntryLocalBindings = foldBlockEntry (\headExpr _ _ -> headLocalBindings headExpr)

newtype ContextualDepths = ContextualDepths (Map ContextualRole ContextualDepth)

emptyContextualDepths :: ContextualDepths
emptyContextualDepths = ContextualDepths Map.empty

contextualDepth :: ContextualRole -> ContextualDepths -> ContextualDepth
contextualDepth role (ContextualDepths depths) =
  Map.findWithDefault zeroSlot role depths

pushContextualDepth :: ContextualRole -> ContextualDepths -> ContextualDepths
pushContextualDepth role (ContextualDepths depths) =
  ContextualDepths (Map.insertWith (\_ current -> nextSlot current) role (nextSlot zeroSlot) depths)

-- | Opaque local lexical + contextual shadowing state accumulated during an
-- AST walk.
data LocalShadow = LocalShadow
  { localShadowBindings :: !LocalBindings
  , localShadowContextualDepths :: !ContextualDepths
  }

emptyLocalShadow :: LocalShadow
emptyLocalShadow = LocalShadow mempty emptyContextualDepths

pushLocalBindings :: LocalBindings -> LocalShadow -> LocalShadow
pushLocalBindings bindings st =
  st { localShadowBindings = bindings <> localShadowBindings st }

pushLocalStaticNames :: [NonEmptyStringLang] -> LocalShadow -> LocalShadow
pushLocalStaticNames [] = id
pushLocalStaticNames names = pushLocalBindings
  (LocalBindings (Strings.langUnion (map Strings.nonEmptyLangToLang names)) Strings.langEmpty Set.empty)

pushLocalContextual :: ContextualRole -> LocalShadow -> LocalShadow
pushLocalContextual role st =
  st { localShadowContextualDepths = pushContextualDepth role (localShadowContextualDepths st) }

enterChildLocalShadow :: ChildScope -> LocalShadow -> LocalShadow
enterChildLocalShadow scope st = LocalShadow
  { localShadowBindings =
      foldMap headLocalBindings (childScopeBindingHeads scope) <> localShadowBindings st
  , localShadowContextualDepths =
      foldr pushContextualDepth (localShadowContextualDepths st) (childScopeContextualRoles scope)
  }

localContextualDepth :: ContextualRole -> LocalShadow -> ContextualDepth
localContextualDepth role = contextualDepth role . localShadowContextualDepths

isLocalDeclHead :: Expression -> LocalShadow -> Bool
isLocalDeclHead headExpr =
  Set.member (normalizeExpression headExpr) . localDeclHeads . localShadowBindings

-- | Kleene-3 decision for whether @ident@ is shadowed by a local binding or an
-- inner contextual surface role:
--   * 'DecisionProved ()': definitely shadowed locally
--   * 'DecisionUndecidable': possibly shadowed by an unevaluated template/dynamic head
--   * 'DecisionRefuted': definitely not shadowed locally
decideLocalShadow :: SimpleIdentifierString -> LocalShadow -> Decision ()
decideLocalShadow ident@(SimpleIdentifierString ne) st
  | Just role <- contextualSurfaceRoleForIdentifier ident
  , localContextualDepth role st > zeroSlot =
      DecisionProved ()
  | decisionProved (Strings.langMember (localStaticLang bindings) (Just ne)) =
      DecisionProved ()
  | decisionNotRefuted (Strings.langMember (localSkeletonLang bindings) (Just ne)) =
      DecisionUndecidable
  | otherwise = DecisionRefuted
  where
    bindings = localShadowBindings st

-- | Extract the single non-empty static identifier targeted by a @Lookup@
-- operand, or 'Nothing' when the lookup is dynamic (or does not denote a
-- single non-empty identifier).
staticLookupIdentifier :: Expression -> Maybe SimpleIdentifierString
staticLookupIdentifier (StringTemplate body) =
  SimpleIdentifierString <$> join (staticStringTemplate body)
staticLookupIdentifier _ = Nothing

--------------------------------------------------------------------------------
-- Pure open-frame dependency and target resolution
--------------------------------------------------------------------------------

-- | Freshly introduced lexical frame layered on top of an opaque enclosing
-- scope: named 'BinderName' capture slots sit above contextual roles so a
-- capture named @it@ shadows contextual @it@ naturally.
data OpenFrame target = OpenFrame
  { openFrameSlots :: ![(BinderName, target)]
  , openFrameContextuals :: !(Map ContextualRole target)
  }

-- | Open frame binding a single fresh contextual role (@ContextualIt@ or
-- @ContextualThis@).
contextualOpenFrame :: ContextualRole -> OpenFrame ()
contextualOpenFrame role = OpenFrame [] (Map.singleton role ())

-- | Open frame binding named capture/parameter slots layered above
-- 'ContextualIt'.
captureOpenFrame :: [(BinderName, target)] -> target -> OpenFrame target
captureOpenFrame slots itTarget =
  OpenFrame slots (Map.singleton ContextualIt itTarget)

-- | Resolve an identifier against the open frame's own bindings (named slots
-- take precedence over contextual surface roles).
resolveOpenFrameIdentifier
  :: OpenFrame target
  -> SimpleIdentifierString
  -> Maybe target
resolveOpenFrameIdentifier frame ident =
  case find (\(binder, _) -> binderNameMatchesReference binder ident) (openFrameSlots frame) of
    Just (_, target) -> Just target
    Nothing ->
      contextualSurfaceRoleForIdentifier ident
        >>= (`Map.lookup` openFrameContextuals frame)

newtype DepDecision = DepDecision { getDepDecision :: Decision () }

instance Semigroup DepDecision where
  DepDecision left <> DepDecision right = DepDecision (decideAny [left, right])

instance Monoid DepDecision where
  mempty = DepDecision DecisionRefuted

-- | Purely decide whether @expr@ may depend on any binding introduced by
-- @frame@:
--   * 'DecisionProved ()': definitely references a frame slot or contextual role
--   * 'DecisionRefuted': proved independent of all bindings in @frame@
--   * 'DecisionUndecidable': may depend dynamically (dynamic @Lookup@,
--     bare/dynamic contextual accessor for a role bound in @frame@,
--     @GenericIntroductionExpression@, or overlapping dynamic local shadow)
decideOpenFrameDependency
  :: OpenFrame target
  -> Expression
  -> Decision ()
decideOpenFrameDependency frame
  | null (openFrameSlots frame) && Map.null (openFrameContextuals frame) =
      const DecisionRefuted
  | otherwise = checkExpr emptyLocalShadow
  where
    hasRole role = Map.member role (openFrameContextuals frame)

    checkExpr :: LocalShadow -> Expression -> Decision ()
    checkExpr local expr
      | Just (role, accessArg) <- contextualAccessRole expr =
          case accessArg of
            ContextualZeroDepth
              | localContextualDepth role local == zeroSlot && hasRole role ->
                  DecisionProved ()
              | otherwise -> DecisionRefuted
            ContextualDynamicDepth ->
              let argDecision = case expr of
                    FunctionApplication _ argExpr -> checkExpr local argExpr
                    _ -> DecisionRefuted
                  chainDecision = if hasRole role then DecisionUndecidable else DecisionRefuted
              in decideAny [argDecision, chainDecision]
    checkExpr local expr = case expr of
      IdentifierReference ident -> checkIdent local ident
      Lookup operand ->
        let operandDecision = checkExpr local operand
            lookupDecision = maybe DecisionUndecidable (checkIdent local)
              (staticLookupIdentifier operand)
        in decideAny [operandDecision, lookupDecision]
      GenericIntroductionExpression _ -> DecisionUndecidable
      _ -> getDepDecision . getConst $ traverseScopedExpressionChildren (visitChild local) expr

    visitChild :: LocalShadow -> ChildScope -> Expression -> Const DepDecision Expression
    visitChild local childScope child
      | childScopeOpensProvider childScope = Const mempty
      | otherwise = Const . DepDecision $ checkExpr (enterChildLocalShadow childScope local) child

    checkIdent :: LocalShadow -> SimpleIdentifierString -> Decision ()
    checkIdent local ident
      | Just role <- contextualRoleForIdentifier ident =
          if hasRole role then DecisionUndecidable else DecisionRefuted
      | otherwise = case decideLocalShadow ident local of
          DecisionProved () -> DecisionRefuted
          DecisionUndecidable ->
            if isJust (resolveOpenFrameIdentifier frame ident)
              then DecisionUndecidable
              else DecisionRefuted
          DecisionRefuted ->
            if isJust (resolveOpenFrameIdentifier frame ident)
              then DecisionProved ()
              else DecisionRefuted
