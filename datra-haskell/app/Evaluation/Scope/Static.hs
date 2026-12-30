-- | Shared static-scope context, opaque local lexical/contextual shadowing
-- state, and pure branch/provider/block-capture traversals shared by closure
-- collection ('Evaluation.Closure'), occurrence dependency analysis
-- ('Evaluation.Scope.Dependency'), and inverse proofs ('Evaluation.Inverse').
module Evaluation.Scope.Static
  ( StaticScopeContext (..)
  , LocalBindings
  , headBindings
  , blockEntryBindings
  , LocalScopeState
  , emptyLocalScopeState
  , pushLocalBindings
  , pushLocalStaticNames
  , pushLocalContextual
  , enterChildLocalScope
  , localContextualDepth
  , LocalIdentResolution (..)
  , classifyLocalIdent
  , staticLookupIdentifier
  , ResolvedBranchProvider (..)
  , resolveBranchProvider
  , CaptureScoping (..)
  , classifyBranchCaptures
  , traverseScopedSequence
  , traverseBranchCaptures
  ) where

import Control.Monad (join)
import Data.List (find)
import Data.List.NonEmpty (NonEmpty)
import Data.List.NonEmpty qualified as NonEmpty
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
import DatraLanguage.AST
  ( DeclarationBranchProvider (..)
  , DeclarationBranchReference (..)
  , DependentDeclaration (..)
  , Expression (..)
  , SimpleIdentifierString (SimpleIdentifierString, simpleIdentifierNonEmpty)
  , StringTemplateInterpolation
  , dependentDeclarationIsLet
  , normalizeExpression
  , staticStringTemplate
  )
import DatraLanguage.ContextualDeclaration
  ( ContextualAccessArgument (ContextualZeroDepth)
  , ContextualDepth
  , ContextualRole (ContextualThis)
  , contextualAccessRole
  , contextualRoleForIdentifier
  , contextualSurfaceRoleForIdentifier
  )
import DatraLanguage.Scoping
  ( ChildScope (..)
  , nonStaticIdentifierBranches
  , staticIdentifierNames
  , traverseScopedDeclaration
  )
import DatraLanguage.SlotIndex (nextSlot, zeroSlot, zipExact)
import DatraTypes
import DatraTypes.Scope
  ( BlockEntry
  , ContextualEntry (contextualEntryProvider)
  , ContextualTarget (ContextualSurface)
  , DeclarationGroup
  , OpenedDeclarationProvider (openedDeclarationProviderGroup)
  , Scope
  , ScopedDependentDeclaration
  , ScopedDependentDeclarationBranch
  , declarationGroupEntries
  , foldBlockEntry
  )
import DatraTypes.Scope.Internal
  ( DependentDeclarationBinding (ContextualDeclarationBinding)
  , ScopedDependentDeclaration (scopedDeclarationBinding)
  )
import DatraTypes.Strings qualified as Strings
import Evaluation.Scope
  ( declarationAcceptsName
  , declarationBranchSkeletonLang
  , openedDeclarationProviderAt
  , resolveDeclarationBranchInGroup
  , resolveStaticDeclarationBranch
  , scopedDeclarationGroupForValue
  , scopedDependentDeclarationEvaluatedImplementation
  )
import Evaluation.Scope.Contextual (contextualEntryProviderAt)

-- | Static declaration-resolution callbacks captured once per evaluation
-- boundary so closure collection, dependency analysis, and inverse proofs
-- resolve lexical names and capture schemas without re-entering 'EvalM'.
data StaticScopeContext = StaticScopeContext
  { staticSelectLexical
      :: Scope
      -> SimpleIdentifierString
      -> Either InterpretingError (Maybe ScopedDependentDeclaration)
  , staticPrepareBranch
      :: ScopedDependentDeclarationBranch
      -> Either InterpretingError PreparedDependentDeclaration
  }

-- | Local bindings introduced inside an expression/block traversal (static
-- literal names, dynamic template/computed heads, and normalized declaration
-- heads for local branch references).
data LocalBindings = LocalBindings
  { localStaticNames :: ![NonEmptyStringLang]
  , localDynamicHeads :: ![NonEmpty (StringTemplateInterpolation Expression)]
  , localDeclHeads :: !(Set Expression)
  }

instance Semigroup LocalBindings where
  LocalBindings s1 d1 h1 <> LocalBindings s2 d2 h2 =
    LocalBindings (s1 <> s2) (d1 <> d2) (Set.union h1 h2)

instance Monoid LocalBindings where
  mempty = LocalBindings [] [] Set.empty

staticBoundNames :: [SimpleIdentifierString] -> [NonEmptyStringLang]
staticBoundNames = map (Strings.nonEmptyLangLiteral . simpleIdentifierNonEmpty)

headBindings :: Expression -> LocalBindings
headBindings headExpr = LocalBindings
  { localStaticNames = staticBoundNames (staticIdentifierNames headExpr)
  , localDynamicHeads = nonStaticIdentifierBranches headExpr
  , localDeclHeads = Set.singleton (normalizeExpression headExpr)
  }

blockEntryBindings :: BlockEntry Expression -> LocalBindings
blockEntryBindings = foldBlockEntry (\headExpr _ _ -> headBindings headExpr)

declarationBindings :: DependentDeclaration Expression -> LocalBindings
declarationBindings = headBindings . dependentDeclarationHead

newtype ContextualDepths = ContextualDepths (Map ContextualRole ContextualDepth)

emptyContextualDepths :: ContextualDepths
emptyContextualDepths = ContextualDepths Map.empty

contextualDepth :: ContextualRole -> ContextualDepths -> ContextualDepth
contextualDepth role (ContextualDepths depths) =
  Map.findWithDefault zeroSlot role depths

pushContextualDepth :: ContextualRole -> ContextualDepths -> ContextualDepths
pushContextualDepth role (ContextualDepths depths) =
  ContextualDepths (Map.insertWith (\_ current -> nextSlot current) role (nextSlot zeroSlot) depths)

-- | Opaque local lexical + contextual shadowing state accumulated during a
-- static AST walk under an enclosing 'Scope'.
data LocalScopeState = LocalScopeState
  { localScopeBindings :: !LocalBindings
  , localScopeContextualDepths :: !ContextualDepths
  }

emptyLocalScopeState :: LocalScopeState
emptyLocalScopeState = LocalScopeState mempty emptyContextualDepths

pushLocalBindings :: LocalBindings -> LocalScopeState -> LocalScopeState
pushLocalBindings bindings st =
  st { localScopeBindings = bindings <> localScopeBindings st }

pushLocalStaticNames :: [NonEmptyStringLang] -> LocalScopeState -> LocalScopeState
pushLocalStaticNames [] = id
pushLocalStaticNames names = pushLocalBindings (LocalBindings names [] Set.empty)

pushLocalContextual :: ContextualRole -> LocalScopeState -> LocalScopeState
pushLocalContextual role st =
  st { localScopeContextualDepths = pushContextualDepth role (localScopeContextualDepths st) }

enterChildLocalScope :: ChildScope -> LocalScopeState -> LocalScopeState
enterChildLocalScope scope st = LocalScopeState
  { localScopeBindings =
      foldMap headBindings (childScopeBindingHeads scope) <> localScopeBindings st
  , localScopeContextualDepths =
      foldr pushContextualDepth (localScopeContextualDepths st) (childScopeContextualRoles scope)
  }

localContextualDepth :: ContextualRole -> LocalScopeState -> ContextualDepth
localContextualDepth role = contextualDepth role . localScopeContextualDepths

isLocalDeclHead :: Expression -> LocalScopeState -> Bool
isLocalDeclHead headExpr =
  Set.member (normalizeExpression headExpr) . localDeclHeads . localScopeBindings

-- | Single-authority classification of an identifier against the current local
-- lexical and contextual shadowing state before falling back to ambient 'Scope'.
data LocalIdentResolution
  = LocalPrivateContextual !ContextualRole
  | LocalShadowedSurfaceContextual !ContextualRole
  | LocalStaticShadow
  | LocalDynamicShadow
  | AmbientLexicalIdent
  deriving (Eq, Show)

classifyLocalIdent :: SimpleIdentifierString -> LocalScopeState -> LocalIdentResolution
classifyLocalIdent ident@(SimpleIdentifierString ne) st
  | Just role <- contextualRoleForIdentifier ident =
      LocalPrivateContextual role
  | Just role <- contextualSurfaceRoleForIdentifier ident
  , localContextualDepth role st > zeroSlot =
      LocalShadowedSurfaceContextual role
  | any (\lang -> decisionProved (Strings.nonEmptyLangMember lang ne))
      (localStaticNames bindings) =
      LocalStaticShadow
  | any (\branch -> decisionNotRefuted (Strings.langMember (declarationBranchSkeletonLang (NonEmpty.toList branch)) (Just ne)))
      (localDynamicHeads bindings) =
      LocalDynamicShadow
  | otherwise = AmbientLexicalIdent
  where
    bindings = localScopeBindings st

-- | Extract the single non-empty static identifier targeted by a @Lookup@
-- operand, or 'Nothing' when the lookup is dynamic (or does not denote a
-- single non-empty identifier).
staticLookupIdentifier :: Expression -> Maybe SimpleIdentifierString
staticLookupIdentifier (StringTemplate body) =
  SimpleIdentifierString <$> join (staticStringTemplate body)
staticLookupIdentifier _ = Nothing

-- | Purely static resolution of a 'DeclarationBranchReference'\'s provider and
-- target branch without evaluating expressions or forcing contextual thunks.
data ResolvedBranchProvider
  = LocalBranchProvider
  | AmbientBranchProvider !(Maybe ScopedDependentDeclarationBranch)
  | EnclosingBranchProvider !(Maybe (OpenedDeclarationProvider, Maybe ScopedDependentDeclarationBranch))
  | CallerBranchProvider !Expression !(Maybe ScopedDependentDeclarationBranch)

resolveBranchProvider
  :: StaticScopeContext
  -> Scope
  -> LocalScopeState
  -> DeclarationBranchReference Expression
  -> ResolvedBranchProvider
resolveBranchProvider ctx scope localState reference =
  case declarationReferenceProvider reference of
    Nothing
      | isLocalDeclHead (declarationReferenceHead reference) localState ->
          LocalBranchProvider
      | otherwise ->
          AmbientBranchProvider (resolveStaticDeclarationBranch reference scope)
    Just (EnclosingProvider depth) ->
      EnclosingBranchProvider $ do
        opened <- openedDeclarationProviderAt depth scope
        pure (opened, resolveDeclarationBranchInGroup reference (openedDeclarationProviderGroup opened))
    Just (CallerProvider providerExpr) ->
      CallerBranchProvider providerExpr $
        resolveStaticCallerProvider ctx scope localState providerExpr
          >>= resolveDeclarationBranchInGroup reference

resolveStaticCallerProvider
  :: StaticScopeContext
  -> Scope
  -> LocalScopeState
  -> Expression
  -> Maybe DeclarationGroup
resolveStaticCallerProvider ctx scope localState = go
  where
    go providerExpr
      | Just (role, ContextualZeroDepth) <- contextualAccessRole providerExpr =
          if localContextualDepth role localState > zeroSlot
            then Nothing
            else contextualEntryProviderAt role zeroSlot scope
    go (IdentifierReference ident) =
      case classifyLocalIdent ident localState of
        AmbientLexicalIdent -> case staticSelectLexical ctx scope ident of
          Right (Just scoped) -> staticDeclarationGroup scoped
          _ -> Nothing
        _ -> Nothing
    go (ScopedExpression rootExpr (IdentifierReference (SimpleIdentifierString fieldNe))) = do
      group <- go rootExpr
      (scoped, _) <- find (declarationAcceptsName fieldNe . fst) (declarationGroupEntries group)
      staticDeclarationGroup scoped
    go _ = Nothing

staticDeclarationGroup :: ScopedDependentDeclaration -> Maybe DeclarationGroup
staticDeclarationGroup scoped = case scopedDeclarationBinding scoped of
  ContextualDeclarationBinding _ ContextualSurface chain ->
    contextualEntryProvider (NonEmpty.head chain)
  _ -> case scopedDependentDeclarationEvaluatedImplementation scoped of
    Just (InterpretedDependentDeclarationValue val) -> scopedDeclarationGroupForValue val
    _ -> Nothing

data CaptureScoping
  = ExpressionCapture
  | BlockCapture
  deriving (Eq, Show)

-- | Align branch capture expressions with their prepared capture slots,
-- distinguishing ordinary expression captures from 'BlockCapture' bodies.
classifyBranchCaptures
  :: StaticScopeContext
  -> ScopedDependentDeclarationBranch
  -> [Expression]
  -> Maybe [(CaptureScoping, Expression)]
classifyBranchCaptures ctx branch captures =
  case staticPrepareBranch ctx branch of
    Right prepared
      | Just pairs <- zipExact (preparedDeclarationCaptures prepared) captures ->
          Just
            [ ( if isBlockCaptureTarget (preparedDependentSlotTarget slot)
                  then BlockCapture
                  else ExpressionCapture
              , expr
              )
            | (slot, expr) <- pairs
            ]
    _ -> Nothing

data BlockItem
  = BlockDecl (DependentDeclaration Expression)
  | BlockExpr Expression

toBlockItem :: Expression -> BlockItem
toBlockItem (DeclarationExpression decl) = BlockDecl decl
toBlockItem expr = BlockExpr expr

fromBlockItem :: BlockItem -> Expression
fromBlockItem (BlockDecl decl) = DeclarationExpression decl
fromBlockItem (BlockExpr expr) = expr

blockItemIsBlockWide :: BlockItem -> Bool
blockItemIsBlockWide (BlockDecl decl) = dependentDeclarationIsLet decl
blockItemIsBlockWide (BlockExpr _) = False

blockItemBindings :: BlockItem -> LocalBindings
blockItemBindings (BlockDecl decl) = declarationBindings decl
blockItemBindings (BlockExpr _) = mempty

-- | Shared block-scoping traversal: items flagged as block-wide (@let@) are
-- visible across the entire sequence, while sequential items become visible
-- only to later items. Returns the visited results and all introduced bindings.
traverseScopedSequence
  :: Applicative f
  => (item -> Bool)
  -> (item -> LocalBindings)
  -> (LocalBindings -> item -> f result)
  -> [item]
  -> f ([result], LocalBindings)
traverseScopedSequence isBlockWide boundOf visit items = step letBound items
  where
    letBound = foldMap boundOf (filter isBlockWide items)

    step introduced [] = pure ([], introduced)
    step introduced (item : rest) =
      let nextIntroduced
            | isBlockWide item = introduced
            | otherwise = boundOf item <> introduced
      in (\result (restResults, finalIntroduced) -> (result : restResults, finalIntroduced))
           <$> visit introduced item
           <*> step nextIntroduced rest

-- | Shared 'Applicative'-polymorphic traversal over classified branch
-- captures, propagating 'ContextualThis' and block-introduced 'LocalBindings'
-- across 'BlockCapture' slots into subsequent captures.
traverseBranchCaptures
  :: Applicative f
  => (LocalScopeState -> Expression -> f Expression)
  -> LocalScopeState
  -> [(CaptureScoping, Expression)]
  -> f [Expression]
traverseBranchCaptures visitExpr = go
  where
    go _ [] = pure []
    go st ((ExpressionCapture, capture) : rest) =
      (:) <$> visitExpr st capture <*> go st rest
    go st ((BlockCapture, capture) : rest) =
      let blockState = pushLocalContextual ContextualThis st
          (traversedCapture, introduced) = traverseBlockCapture blockState capture
          nextState = pushLocalBindings introduced blockState
      in (:) <$> traversedCapture <*> go nextState rest

    traverseBlockCapture st capture = case capture of
      DeclarationExpression decl ->
        ( DeclarationExpression <$> visitBlockDecl st decl
        , declarationBindings decl
        )
      AtlasMap entries ->
        let items = map toBlockItem entries
            introduced = foldMap blockItemBindings items
            traversed = AtlasMap . map fromBlockItem . fst <$>
              traverseScopedSequence blockItemIsBlockWide blockItemBindings
                (\localDecls item ->
                  let itemState = pushLocalBindings localDecls st
                  in case item of
                      BlockDecl decl -> BlockDecl <$> visitBlockDecl itemState decl
                      BlockExpr expr -> BlockExpr <$> visitExpr itemState expr)
                items
        in (traversed, introduced)
      _ -> (visitExpr st capture, mempty)

    visitBlockDecl st =
      traverseScopedDeclaration $ \childScope child ->
        if childScopeOpensProvider childScope
          then pure child
          else visitExpr (enterChildLocalScope childScope st) child
