-- | Pure syntactic scoping and static binder extraction over Datra ASTs.
-- Single authority for static identifier-name collection, capture-slot head
-- extraction, and lexical/contextual scope transitions across expression
-- traversals.
module DatraLanguage.Scoping
  ( ChildScope (..)
  , staticIdentifierNames
  , isLiteralBranch
  , nonStaticIdentifierBranches
  , declarationCaptureHeads
  , DependentBindingKind (..)
  , captureSlotHead
  , genericBinders
  , traverseScopedBlockEntry
  , traverseScopedSequence
  , traverseScopedBranchCaptures
  , traverseScopedExpressionChildren
  ) where

import Data.List (nub)
import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST
import DatraLanguage.ContextualDeclaration (ContextualRole (..))
import DatraLanguage.DependentDeclaration
  ( BlockEntry
  , identifierExpressionBranches
  , traverseBlockEntry
  )

-- | Scope additions introduced by an AST node for one of its direct children,
-- preserving raw binding head expressions without erasing non-singleton or
-- template heads down to simple identifiers.
data ChildScope = ChildScope
  { childScopeBindingHeads :: [Expression]
  , childScopeContextualRoles :: [ContextualRole]
  , childScopeOpensProvider :: Bool
  }
  deriving (Eq, Show)

instance Semigroup ChildScope where
  ChildScope h1 r1 p1 <> ChildScope h2 r2 p2 =
    ChildScope (h1 <> h2) (r1 <> r2) (p1 || p2)

instance Monoid ChildScope where
  mempty = ChildScope [] [] False

emptyChildScope :: ChildScope
emptyChildScope = mempty

lexicalChildScope :: [Expression] -> ChildScope
lexicalChildScope heads = ChildScope heads [] False

contextualChildScope :: ContextualRole -> ChildScope
contextualChildScope role = ChildScope [] [role] False

providerChildScope :: ChildScope
providerChildScope = ChildScope [] [] True

-- | Whether every segment of an identifier branch is a static literal (no
-- capture interpolations).
isLiteralBranch :: NonEmpty.NonEmpty (StringTemplateInterpolation Expression) -> Bool
isLiteralBranch = all isLiteral
  where
    isLiteral (TemplateLiteral _) = True
    isLiteral (TemplateInterpolation _) = False

-- | Collect every statically literal identifier name in an identifier head,
-- delegating directly to 'identifierExpressionBranches'.
staticIdentifierNames :: Expression -> [SimpleIdentifierString]
staticIdentifierNames headExpression =
  [ SimpleIdentifierString literal
  | TemplateLiteral literal NonEmpty.:| [] <- identifierExpressionBranches headExpression
  ]

-- | Non-static identifier branches of a head expression that could dynamically
-- match names at runtime (parameterized templates or dynamic @$expr@ heads).
nonStaticIdentifierBranches
  :: Expression
  -> [NonEmpty.NonEmpty (StringTemplateInterpolation Expression)]
nonStaticIdentifierBranches headExpression = case identifierExpressionBranches headExpression of
  [] -> [TemplateInterpolation headExpression NonEmpty.:| []]
  branches -> filter (not . isLiteralBranch) branches

-- | Whether a dependent identifier binding or named template capture slot was
-- written with @:@ (a type annotation, rejecting singletons) or @:=@ (a value
-- binding, permitting both singletons and federations).
data DependentBindingKind
  = TypedBinding
  | ValueBinding
  deriving (Show)

-- | Syntactic identifier head of a named capture slot (@%(name : T)@,
-- @%(name := v)@, or @%(name : T := v)@) inside a declaration head template.
captureSlotHead :: Expression -> Maybe Expression
captureSlotHead (DeclarationExpression declaration) =
  fst <$> unmodifiedDeclaration declaration
captureSlotHead _ = Nothing

-- | Raw identifier head expressions of every named capture slot declared in a
-- declaration head, preserving non-singleton and template heads.
declarationCaptureHeads :: Expression -> [Expression]
declarationCaptureHeads headExpression = nub
  [ nameExpression
  | template <- identifierExpressionBranches headExpression
  , TemplateInterpolation value <- NonEmpty.toList template
  , Just nameExpression <- [captureSlotHead value]
  ]

-- | The written domain is the sole source of generic introductions.
-- Nested functions establish a new owner for their domains.
genericBinders :: Expression -> [GenericArgument Expression]
genericBinders = go
  where
    go expressionValue = case expressionValue of
      FunctionTypeExpression {} -> []
      GenericIntroductionExpression introduction -> [introduction]
      _ -> concatMap go (expressionChildren expressionValue)

-- | Generic binder head expressions introduced directly by a function domain
-- (stopping at nested function types).
domainGenericHeads :: Expression -> [Expression]
domainGenericHeads = map genericArgumentName . genericBinders

-- | Ordinary parameter head expressions bound by a function domain (stopping
-- at nested function types and generic introductions).
domainParameterHeads :: Expression -> [Expression]
domainParameterHeads = go
  where
    go expressionValue = case expressionValue of
      DeclarationExpression declaration ->
        maybe [] (pure . fst) (unmodifiedDeclaration declaration)
      FunctionTypeExpression {} -> []
      GenericIntroductionExpression {} -> []
      _ -> concatMap go (expressionChildren expressionValue)

-- | Whether every branch of a declaration head has at least one capture
-- interpolation (matching 'Evaluation.Declaration.evaluateDeclarationPayload',
-- which binds local @ContextualIt@ on the body iff captures are non-empty).
allBranchesParameterized :: Expression -> Bool
allBranchesParameterized headExpression = case identifierExpressionBranches headExpression of
  [] -> False
  branches -> not (any isLiteralBranch branches)

-- | Standalone expression declarations (@a : T@, @a := v@, @a : T := v@)
-- evaluate with bidirectional @ContextualIt@ on both head and body.
standaloneDeclarationChildVisitors
  :: (ChildScope -> Expression -> f Expression)
  -> Expression
  -> (Expression -> f Expression, Expression -> f Expression)
standaloneDeclarationChildVisitors visit _ =
  ( visit (contextualChildScope ContextualIt)
  , visit (contextualChildScope ContextualIt)
  )

-- | Block declarations never bind bidirectional @ContextualIt@ in their heads,
-- and bind @ContextualIt@ in their bodies only when every head branch is
-- parameterized (0-capture block entries inherit enclosing @it@).
blockDeclarationChildVisitors
  :: (ChildScope -> Expression -> f Expression)
  -> Expression
  -> (Expression -> f Expression, Expression -> f Expression)
blockDeclarationChildVisitors visit headExpr =
  ( visit emptyChildScope
  , visit (ChildScope
      (declarationCaptureHeads headExpr)
      [ContextualIt | allBranchesParameterized headExpr]
      False)
  )

traverseScopedDeclarationWith
  :: Applicative f
  => ((ChildScope -> Expression -> f Expression) -> Expression -> (Expression -> f Expression, Expression -> f Expression))
  -> (ChildScope -> Expression -> f Expression)
  -> DependentDeclaration Expression
  -> f (DependentDeclaration Expression)
traverseScopedDeclarationWith visitors visit decl =
  let (visitHead, visitBody) = visitors visit (dependentDeclarationHead decl)
  in traverseDependentDeclaration visitHead visitBody visitBody decl

-- | Traverse an admitted block entry's executable children with block
-- declaration scoping (capture-slot heads and parameterized-branch @it@).
traverseScopedBlockEntry
  :: Applicative f
  => (ChildScope -> Expression -> f Expression)
  -> BlockEntry Expression
  -> f (BlockEntry Expression)
traverseScopedBlockEntry visit = traverseBlockEntry (blockDeclarationChildVisitors visit)

-- | Shared block-scoping traversal: items flagged as block-wide (@let@) are
-- visible across the entire sequence, while sequential items become visible
-- only to later items. Returns the visited results and all introduced bindings.
traverseScopedSequence
  :: (Applicative f, Monoid b)
  => (item -> Bool)
  -> (item -> b)
  -> (b -> item -> f result)
  -> [item]
  -> f ([result], b)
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

-- | Traverse branch captures, propagating 'ContextualThis' and block-wide
-- (@let@) / sequential declaration heads introduced by 'BlockBranchCapture'
-- slots into subsequent items and subsequent captures.
traverseScopedBranchCaptures
  :: Applicative f
  => (ChildScope -> Expression -> f Expression)
  -> [BranchCapture Expression]
  -> f [BranchCapture Expression]
traverseScopedBranchCaptures visit = go emptyChildScope
  where
    go _ [] = pure []
    go acc ((ExpressionBranchCapture expr) : rest) =
      (:)
        <$> (ExpressionBranchCapture <$> visit acc expr)
        <*> go acc rest
    go acc ((BlockBranchCapture expr) : rest) =
      let blockScope = contextualChildScope ContextualThis <> acc
          (traversedCapture, introducedHeads) = traverseBlock blockScope expr
          nextScope = lexicalChildScope introducedHeads <> blockScope
      in (:) <$> (BlockBranchCapture <$> traversedCapture) <*> go nextScope rest
    go acc ((GroupedBranchCaptures members) : rest) =
      (:)
        <$> (GroupedBranchCaptures <$> traverse (go acc) members)
        <*> go acc rest

    traverseBlock blockScope capture = case capture of
      DeclarationExpression decl ->
        ( DeclarationExpression <$> traverseScopedDeclarationWith blockDeclarationChildVisitors (visit . (blockScope <>)) decl
        , [dependentDeclarationHead decl]
        )
      AtlasMap entries ->
        let isLetEntry (DeclarationExpression decl) = dependentDeclarationIsLet decl
            isLetEntry _ = False
            entryHeads (DeclarationExpression decl) = [dependentDeclarationHead decl]
            entryHeads _ = []
            visitItem introduced item =
              let itemScope = lexicalChildScope introduced <> blockScope
              in case item of
                  DeclarationExpression decl ->
                    DeclarationExpression <$> traverseScopedDeclarationWith blockDeclarationChildVisitors (visit . (itemScope <>)) decl
                  _ -> visit itemScope item
        in ( AtlasMap . fst <$> traverseScopedSequence isLetEntry entryHeads visitItem entries
           , foldMap entryHeads entries
           )
      _ -> (visit blockScope capture, [])

-- | Traverse the direct executable children of an expression, supplying the
-- lexical names, local contextual roles, and opened-provider boundary
-- introduced for each child. Non-scoping constructors delegate directly to
-- 'traverseExpressionChildren'.
traverseScopedExpressionChildren
  :: Applicative f
  => (ChildScope -> Expression -> f Expression)
  -> Expression
  -> f Expression
traverseScopedExpressionChildren visit expression = case expression of
  FunctionApplication sig body
    | Just (domain, codomain) <- functionTypeSignature sig ->
        let genericHeads = domainGenericHeads domain
            sigScope = lexicalChildScope genericHeads
            bodyScope = case body of
              DeclarationBranchApplication {} ->
                ChildScope (domainParameterHeads domain <> genericHeads) [ContextualIt] False
              _ -> emptyChildScope
        in FunctionApplication
            <$> (FunctionTypeExpression
                  <$> visit sigScope domain
                  <*> visit sigScope codomain)
            <*> visit bodyScope body
  FunctionTypeExpression domain codomain ->
    let sigScope = lexicalChildScope (domainGenericHeads domain)
    in FunctionTypeExpression
        <$> visit sigScope domain
        <*> visit sigScope codomain
  Fun operand ->
    Fun <$> visit (contextualChildScope ContextualThis) operand
  MaybeThen left right ->
    MaybeThen
      <$> visit emptyChildScope left
      <*> visit (contextualChildScope ContextualIt) right
  ScopedExpression source body ->
    ScopedExpression
      <$> visit emptyChildScope source
      <*> visit providerChildScope body
  DeclarationExpression declaration ->
    DeclarationExpression <$> traverseScopedDeclarationWith standaloneDeclarationChildVisitors visit declaration
  DeclarationBranchApplication reference captures ->
    DeclarationBranchApplication
      <$> ((\provider -> reference { declarationReferenceProvider = provider })
            <$> traverse (traverse (visit emptyChildScope)) (declarationReferenceProvider reference))
      <*> traverseScopedBranchCaptures visit captures
  _ -> traverseExpressionChildren (visit emptyChildScope) expression
