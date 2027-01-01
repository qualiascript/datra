-- | The single semantic view of declarations used by syntax rewriting,
-- evaluation, and AST-category capture.
module DatraLanguage.DependentDeclaration
  ( DependentDeclaration
  , dependentDeclarationHead
  , dependentDeclarationModifierApplications
  , dependentDeclarationBody
  , DependentDeclarationBody (..)
  , DependentDeclarationBranch
  , DeclarationModifier (..)
  , DeclarationVisibility (..)
  , DeclarationRole (..)
  , ShadowingProtection (..)
  , protectionAnnotation
  , isShadowProtected
  , eraseProtectionAnnotation
  , BlockDeclarationModifiers (..)
  , defaultBlockModifiers
  , blockModifiersToList
  , BlockEntry
  , blockEntryIsBlockWide
  , valueBlockEntry
  , foldBlockEntry
  , traverseBlockEntry
  , BlockAdmission (..)
  , admitBlockDeclaration
  , admitBlockExpression
  , declareType
  , declareValue
  , declareTypedValue
  , declareWithBody
  , addDeclarationModifier
  , addDeclarationModifiers
  , stripOuterDeclarationModifier
  , unmodifiedDeclaration
  , dependentDeclarationIsLet
  , dependentDeclarationIsDefinition
  , dependentDeclarationIsRule
  , dependentDeclaration
  , dependentDeclarationBranches
  , dependentDeclarationHeadBranches
  , dependentDeclarationBranchHead
  , dependentDeclarationBranchOrdinal
  , dependentDeclarationBranchTemplate
  , BranchCaptureGroup
  , emptyBranchCaptureGroup
  , flatBranchCaptureGroup
  , branchCaptureGroup
  , foldBranchCaptureGroup
  , traverseBranchCaptureGroupWith
  , traverseBranchCaptures
  , groupBranchCaptures
  , topLevelBranchCaptures
  , identifierExpressionBranches
  , literalTemplateBranches
  , dependentDeclarationCandidate
  , invalidDependentDeclarationModifiers
  ) where

import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (isJust, mapMaybe)
import DatraLanguage.AST
import DatraLanguage.ConcreteSyntax (sourceSpaceByte)
import DatraLanguage.SlotIndex (indexedSlots)
import DatraTypes.Strings.Internal.Text
  ( NonEmptyDatraString
  , fromByte
  , nonEmptyFromText
  )

-- | Private structured representation of one expanded branch, keeping literal
-- text, capture interpolations, and coalized group boundaries in a single
-- source of truth.
data BranchPart
  = BranchLiteral !NonEmptyDatraString
  | BranchCaptureSlot !Expression
  | BranchCaptureGroup !(NonEmpty [BranchPart])
  deriving (Eq, Show)

-- | Private structured pairing of a branch's '[BranchPart]' with a flat full or
-- partial list of captures.
data PairedBranchCapture a
  = PairedLeaf !a
  | PairedGroup !(NonEmpty [PairedBranchCapture a])
  deriving (Functor, Foldable, Traversable)

-- | Opaque grouped capture structure matching a branch's coalized capture
-- groups. 'Traversable' visits retained capture leaves in left-to-right order
-- without exposing internal group constructors.
newtype BranchCaptureGroup a = MkBranchCaptureGroup [PairedBranchCapture a]
  deriving (Functor, Foldable, Traversable)

branchHasCaptures :: [BranchPart] -> Bool
branchHasCaptures = any hasCap
  where
    hasCap (BranchLiteral _) = False
    hasCap (BranchCaptureSlot _) = True
    hasCap (BranchCaptureGroup members) = any branchHasCaptures members

pairBranchParts :: [BranchPart] -> [a] -> ([PairedBranchCapture a], [a])
pairBranchParts [] rest = ([], rest)
pairBranchParts (part : parts) rest = case part of
  BranchLiteral _ -> pairBranchParts parts rest
  BranchCaptureSlot _ -> case rest of
    x : xs ->
      let (more, remaining) = pairBranchParts parts xs
      in (PairedLeaf x : more, remaining)
    [] -> ([], [])
  BranchCaptureGroup members ->
    let (pairedMembers, afterGroup) = pairMembers (NonEmpty.toList members) rest
        (more, remaining) = pairBranchParts parts afterGroup
        nonEmptyMembers = filter (not . null) pairedMembers
    in case NonEmpty.nonEmpty nonEmptyMembers of
         Just ne -> (PairedGroup ne : more, remaining)
         Nothing -> (more, remaining)
  where
    pairMembers [] xs = ([], xs)
    pairMembers (m : ms) xs =
      let (pairedM, afterM) = pairBranchParts m xs
          (pairedMs, afterAll) = pairMembers ms afterM
      in (pairedM : pairedMs, afterAll)

-- | One alternative of a dependent declaration head. The constructor remains
-- private so the owner, ordinal, total branch template, and structured branch
-- parts can only be created together by 'dependentDeclarationBranches'.
data DependentDeclarationBranch = DependentDeclarationBranch
  Expression
  !BranchIndex
  !(NonEmpty (StringTemplateInterpolation Expression))
  ![BranchPart]
  deriving (Eq, Show)

dependentDeclarationBranches
  :: DependentDeclaration Expression
  -> [DependentDeclarationBranch]
dependentDeclarationBranches = dependentDeclarationHeadBranches
  . dependentDeclarationHead

dependentDeclarationHeadBranches
  :: Expression
  -> [DependentDeclarationBranch]
dependentDeclarationHeadBranches headExpression =
  [ DependentDeclarationBranch headExpression idx template parts
  | (idx, (template, parts)) <- indexedSlots (identifierExpressionCompiledBranches headExpression)
  ]

dependentDeclarationBranchHead
  :: DependentDeclarationBranch
  -> Expression
dependentDeclarationBranchHead
    (DependentDeclarationBranch headExpression _ _ _) =
  headExpression

dependentDeclarationBranchOrdinal :: DependentDeclarationBranch -> BranchIndex
dependentDeclarationBranchOrdinal
    (DependentDeclarationBranch _ ordinal _ _) =
  ordinal

dependentDeclarationBranchTemplate
  :: DependentDeclarationBranch
  -> NonEmpty (StringTemplateInterpolation Expression)
dependentDeclarationBranchTemplate
    (DependentDeclarationBranch _ _ template _) = template

-- | Traverse a flat sequence of captures arranged according to a branch's
-- opaque capture-group structure. Within each member, @onItem@ runs
-- left-to-right; each coalized group invokes @onGroup@ with the non-empty list
-- of sibling member actions. Capture-free (single-identifier) branches applied
-- to an operand traverse linearly.
traverseBranchCaptures
  :: Applicative f
  => (a -> f b)
  -> (NonEmpty (f [b]) -> f [b])
  -> DependentDeclarationBranch
  -> [a]
  -> f [b]
traverseBranchCaptures onItem onGroup (DependentDeclarationBranch _ _ _ parts) items
  | not (branchHasCaptures parts) = traverse onItem items
  | otherwise = goList (fst (pairBranchParts parts items))
  where
    goList [] = pure []
    goList (PairedLeaf a : rest) = (:) <$> onItem a <*> goList rest
    goList (PairedGroup members : rest) =
      (<>) <$> onGroup (fmap goList members) <*> goList rest

-- | Empty capture group for zero-capture branches.
emptyBranchCaptureGroup :: BranchCaptureGroup a
emptyBranchCaptureGroup = MkBranchCaptureGroup []

-- | Flat ungrouped capture sequence for branches without coalized groups.
flatBranchCaptureGroup :: [a] -> BranchCaptureGroup a
flatBranchCaptureGroup = MkBranchCaptureGroup . map PairedLeaf

-- | Pair a flat capture list with a branch's opaque coalized group structure.
branchCaptureGroup
  :: DependentDeclarationBranch
  -> [a]
  -> BranchCaptureGroup a
branchCaptureGroup (DependentDeclarationBranch _ _ _ parts) items
  | not (branchHasCaptures parts) = flatBranchCaptureGroup items
  | otherwise = MkBranchCaptureGroup (fst (pairBranchParts parts items))

-- | Fold a 'BranchCaptureGroup' bottom-up by combining each coalized sibling
-- group with @onGroup@.
foldBranchCaptureGroup
  :: (NonEmpty [a] -> a)
  -> BranchCaptureGroup a
  -> [a]
foldBranchCaptureGroup onGroup (MkBranchCaptureGroup items) = go items
  where
    go [] = []
    go (PairedLeaf a : rest) = a : go rest
    go (PairedGroup members : rest) = onGroup (fmap go members) : go rest

-- | Traverse a branch's captures with an explicit sibling-group combinator
-- (e.g. isolating scope/inline-binding state across sibling members),
-- returning both a monoidal side-output and the retained 'BranchCaptureGroup'.
-- Returning 'Nothing' omits a leaf from the positional group; groups whose
-- members are all empty are omitted automatically.
traverseBranchCaptureGroupWith
  :: (Monad m, Monoid w)
  => (a -> m (w, Maybe b))
  -> (forall r. NonEmpty (m r) -> m (NonEmpty r))
  -> DependentDeclarationBranch
  -> [a]
  -> m (w, BranchCaptureGroup b)
traverseBranchCaptureGroupWith onItem onGroup branch items = do
  let MkBranchCaptureGroup paired = branchCaptureGroup branch items
  (w, kept) <- goList paired
  pure (w, MkBranchCaptureGroup kept)
  where
    goList [] = pure (mempty, [])
    goList (PairedLeaf a : rest) = do
      (w1, mb) <- onItem a
      (w2, more) <- goList rest
      pure (w1 <> w2, maybe more ((: more) . PairedLeaf) mb)
    goList (PairedGroup members : rest) = do
      memberResults <- onGroup (fmap goList members)
      let w1 = foldMap fst memberResults
          keptMembers = filter (not . null) (map snd (NonEmpty.toList memberResults))
      (w2, more) <- goList rest
      let groupItem = case NonEmpty.nonEmpty keptMembers of
            Nothing -> more
            Just ne -> PairedGroup ne : more
      pure (w1 <> w2, groupItem)

-- | Structure a flat list of leaf 'BranchCapture's into the branch's coalized
-- 'GroupedBranchCaptures' hierarchy for 'DeclarationBranchApplication'.
groupBranchCaptures
  :: DependentDeclarationBranch
  -> [BranchCapture expr]
  -> [BranchCapture expr]
groupBranchCaptures branch =
  foldBranchCaptureGroup GroupedBranchCaptures . branchCaptureGroup branch

-- | Retain only top-level (ungrouped) captures from a full or partial
-- left-to-right prefix of a branch's captures.
topLevelBranchCaptures
  :: DependentDeclarationBranch
  -> [a]
  -> [a]
topLevelBranchCaptures (DependentDeclarationBranch _ _ _ parts) items
  | not (branchHasCaptures parts) = items
  | otherwise = [a | PairedLeaf a <- fst (pairBranchParts parts items)]

flattenBranchParts :: [BranchPart] -> [StringTemplateInterpolation Expression]
flattenBranchParts = concatMap go
  where
    go (BranchLiteral literal) = [TemplateLiteral literal]
    go (BranchCaptureSlot expr) = [TemplateInterpolation expr]
    go (BranchCaptureGroup members) =
      foldl joinSegmentLists [] (fmap flattenBranchParts members)

finalizeBranchParts
  :: [BranchPart]
  -> Maybe (NonEmpty (StringTemplateInterpolation Expression), [BranchPart])
finalizeBranchParts parts =
  (, parts) <$> NonEmpty.nonEmpty (coalesceLiterals (flattenBranchParts parts))

identifierExpressionCompiledBranches
  :: Expression
  -> [(NonEmpty (StringTemplateInterpolation Expression), [BranchPart])]
identifierExpressionCompiledBranches =
  mapMaybe finalizeBranchParts . identifierBranches
  where
    identifierBranches (LiteralTemplate part) =
      templatePartBranches part
    identifierBranches (EitherType left right) =
      identifierBranches left <> identifierBranches right
    identifierBranches (OptionalType present) =
      identifierBranches present <> [[]]
    identifierBranches (StringTemplate body) =
      [map fromInterpolation (stringTemplateBodySegments body)]
    identifierBranches (IdentifierExpression inner)
      | isStructuralHead inner = identifierBranches inner
      | otherwise = [[BranchCaptureSlot (IdentifierExpression inner)]]
    identifierBranches expressionValue =
      [[BranchCaptureSlot expressionValue]]

    fromInterpolation (TemplateLiteral literal) = BranchLiteral literal
    fromInterpolation (TemplateInterpolation expr) = BranchCaptureSlot expr

    isStructuralHead expr = case expr of
      LiteralTemplate {} -> True
      StringTemplate {} -> True
      EitherType {} -> True
      OptionalType {} -> True
      IdentifierExpression {} -> True
      _ -> False

identifierExpressionBranches
  :: Expression
  -> [NonEmpty (StringTemplateInterpolation Expression)]
identifierExpressionBranches = map fst . identifierExpressionCompiledBranches

literalTemplateBranches
  :: LiteralTemplatePart Expression
  -> [NonEmpty (StringTemplateInterpolation Expression)]
literalTemplateBranches =
  mapMaybe (fmap fst . finalizeBranchParts) . templatePartBranches

templatePartBranches
  :: LiteralTemplatePart Expression
  -> [[BranchPart]]
templatePartBranches part = case part of
  LiteralTemplateLiteral name ->
    [[BranchLiteral literal | Just literal <- [nonEmptyFromText name]]]
  LiteralTemplateCapture expressionValue ->
    [[BranchCaptureSlot expressionValue]]
  LiteralTemplateSequence parts ->
    joinBranchPartSequences (map templatePartBranches (NonEmpty.toList parts))
  LiteralTemplateCoalizedGroup members ->
    combineBranchPartGroups (map templatePartBranches (NonEmpty.toList members))
  LiteralTemplateEither left right ->
    templatePartBranches left <> templatePartBranches right
  LiteralTemplateOptional present ->
    templatePartBranches present <> [[]]

sourceSpaceDatra :: NonEmptyDatraString
sourceSpaceDatra = fromByte sourceSpaceByte

joinSegmentLists
  :: [StringTemplateInterpolation Expression]
  -> [StringTemplateInterpolation Expression]
  -> [StringTemplateInterpolation Expression]
joinSegmentLists [] suffix = suffix
joinSegmentLists prefix [] = prefix
joinSegmentLists prefix suffix =
  prefix <> [TemplateLiteral sourceSpaceDatra] <> suffix

joinBranchPartLists :: [BranchPart] -> [BranchPart] -> [BranchPart]
joinBranchPartLists [] suffix = suffix
joinBranchPartLists prefix [] = prefix
joinBranchPartLists prefix suffix =
  prefix <> [BranchLiteral sourceSpaceDatra] <> suffix

joinBranchPartSequences :: [[[BranchPart]]] -> [[BranchPart]]
joinBranchPartSequences = foldl combine [[]]
  where
    combine prefixes suffixes =
      [ joinBranchPartLists prefix suffix
      | prefix <- prefixes
      , suffix <- suffixes
      ]

combineBranchPartGroups :: [[[BranchPart]]] -> [[BranchPart]]
combineBranchPartGroups memberAlternatives =
  [ maybe [] (pure . BranchCaptureGroup) (NonEmpty.nonEmpty combo)
  | combo <- sequence memberAlternatives
  ]

coalesceLiterals
  :: [StringTemplateInterpolation Expression]
  -> [StringTemplateInterpolation Expression]
coalesceLiterals = foldr prepend []
  where
    prepend (TemplateLiteral prefix) (TemplateLiteral suffix : rest) =
      TemplateLiteral (prefix <> suffix) : rest
    prepend segment rest = segment : rest

-- | Recognize any syntactic 'DeclarationExpression' (including type-only and
-- typed-value forms) so modifier syntax rules can attach modifiers before
-- block-level validation runs.
dependentDeclaration :: Expression -> Maybe (DependentDeclaration Expression)
dependentDeclaration (DeclarationExpression semantic) = Just semantic
dependentDeclaration _ = Nothing

-- | Normalized block-level visibility of a validated declaration.
data DeclarationVisibility
  = SequentialDeclaration
  | BlockWideLet
  deriving (Eq, Ord, Show)

-- | Normalized block-level semantic role of a validated declaration.
data DeclarationRole
  = ValueDeclaration
  | SyntaxRuleDeclaration
  deriving (Eq, Ord, Show)

-- | Normalized @def@ shadowing protection. Only a @def@-protected declaration
-- may carry a block-level type annotation.
data ShadowingProtection annotation
  = UnprotectedDeclaration
  | ProtectedDeclaration (Maybe annotation)
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

protectionAnnotation :: ShadowingProtection annotation -> Maybe annotation
protectionAnnotation (ProtectedDeclaration ann) = ann
protectionAnnotation UnprotectedDeclaration = Nothing

isShadowProtected :: ShadowingProtection annotation -> Bool
isShadowProtected (ProtectedDeclaration _) = True
isShadowProtected UnprotectedDeclaration = False

eraseProtectionAnnotation :: ShadowingProtection a -> ShadowingProtection b
eraseProtectionAnnotation (ProtectedDeclaration _) = ProtectedDeclaration Nothing
eraseProtectionAnnotation UnprotectedDeclaration = UnprotectedDeclaration

-- | Canonical normalized modifiers for a validated block declaration, making
-- invalid modifier order/duplication and non-@def@ annotations unrepresentable.
data BlockDeclarationModifiers annotation = BlockDeclarationModifiers
  { declVisibility :: !DeclarationVisibility
  , declRole :: !DeclarationRole
  , declProtection :: !(ShadowingProtection annotation)
  }
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

defaultBlockModifiers :: BlockDeclarationModifiers annotation
defaultBlockModifiers = BlockDeclarationModifiers
  SequentialDeclaration
  ValueDeclaration
  UnprotectedDeclaration

blockModifiersToList :: BlockDeclarationModifiers annotation -> [DeclarationModifier]
blockModifiersToList mods =
  [DeclarationRule | declRole mods == SyntaxRuleDeclaration]
    <> [DeclarationDef | isShadowProtected (declProtection mods)]
    <> [DeclarationLet | declVisibility mods == BlockWideLet]

-- | Opaque admitted block entry produced by 'admitBlockDeclaration' /
-- 'admitBlockExpression'. Does not assume every future block entry is a
-- declaration: structural consumers use 'blockEntryIsBlockWide',
-- 'traverseBlockEntry', and 'Functor'/'Foldable'/'Traversable', while
-- interpreter boundaries dispatch exhaustively via 'foldBlockEntry'.
data BlockEntry expr
  = BlockDeclarationEntry !expr !(BlockDeclarationModifiers expr) !expr
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

-- | Whether a block entry is visible across the entire enclosing block frame
-- (e.g. @let@ declarations) rather than only sequentially to later entries.
blockEntryIsBlockWide :: BlockEntry expr -> Bool
blockEntryIsBlockWide (BlockDeclarationEntry _ mods _) =
  declVisibility mods == BlockWideLet

-- | Total constructor for a plain unmodified value entry (@head := impl@),
-- which is always block-admissible.
valueBlockEntry :: expr -> expr -> BlockEntry expr
valueBlockEntry headExpr = BlockDeclarationEntry headExpr defaultBlockModifiers

-- | Total exhaustive eliminator over 'BlockEntry'.
foldBlockEntry
  :: (expr -> BlockDeclarationModifiers expr -> expr -> r)
  -> BlockEntry expr
  -> r
foldBlockEntry onDeclaration (BlockDeclarationEntry headExpr mods impl) =
  onDeclaration headExpr mods impl

-- | Shape-preserving traversal over a 'BlockEntry', supplying each entry's
-- head to derive the head and body child visitors without exposing
-- declaration-specific fields.
traverseBlockEntry
  :: Applicative f
  => (expr -> (expr -> f nextExpr, expr -> f nextExpr))
  -> BlockEntry expr
  -> f (BlockEntry nextExpr)
traverseBlockEntry visitors (BlockDeclarationEntry headExpr mods impl) =
  let (visitHead, visitBody) = visitors headExpr
  in BlockDeclarationEntry
       <$> visitHead headExpr
       <*> traverse visitBody mods
       <*> visitBody impl

-- | Result of running the block-entry admission algorithm on a candidate.
data BlockAdmission expr
  = AdmittedBlockEntry !(BlockEntry expr)
  | InvalidBlockEntryModifiers ![DeclarationModifier] ![DeclarationModifier]
  | RejectedBlockEntry
  deriving (Eq, Show)

-- | Single block-entry admission authority for a declaration: requires
-- canonical modifier order/uniqueness, a provided value ('DeclaredValue' or
-- 'DeclaredTypedValue'), and 'DeclarationDef' whenever a type annotation is
-- present.
admitBlockDeclaration
  :: DependentDeclaration expr
  -> BlockAdmission expr
admitBlockDeclaration declaration
  | Just (written, canonical) <- invalidDependentDeclarationModifiers declaration =
      InvalidBlockEntryModifiers written canonical
  | otherwise =
      let headExpr = dependentDeclarationHead declaration
          visibility = if dependentDeclarationIsLet declaration
            then BlockWideLet
            else SequentialDeclaration
          role = if dependentDeclarationIsRule declaration
            then SyntaxRuleDeclaration
            else ValueDeclaration
          protection ann = if dependentDeclarationIsDefinition declaration
            then ProtectedDeclaration ann
            else UnprotectedDeclaration
      in case dependentDeclarationBody declaration of
          DeclaredValue impl ->
            AdmittedBlockEntry
              (BlockDeclarationEntry headExpr (BlockDeclarationModifiers visibility role (protection Nothing)) impl)
          DeclaredTypedValue ann impl
            | dependentDeclarationIsDefinition declaration ->
                AdmittedBlockEntry
                  (BlockDeclarationEntry headExpr
                    (BlockDeclarationModifiers visibility role (ProtectedDeclaration (Just ann)))
                    impl)
            | otherwise -> RejectedBlockEntry
          DeclaredType _ -> RejectedBlockEntry

-- | Reject top-level optional heads (@a? := v@) in block admission, since a
-- block declaration name cannot be empty.
admitBlockExpressionDeclaration
  :: DependentDeclaration Expression
  -> BlockAdmission Expression
admitBlockExpressionDeclaration declaration = case dependentDeclarationHead declaration of
  OptionalType _ -> RejectedBlockEntry
  _ -> admitBlockDeclaration declaration

-- | Single block-entry admission authority for an arbitrary expression.
-- Returns 'Nothing' when the expression is not a static declaration candidate
-- (for example a macro application that must be evaluated before admission).
admitBlockExpression :: Expression -> Maybe (BlockAdmission Expression)
admitBlockExpression = fmap admitBlockExpressionDeclaration . dependentDeclaration

invalidDependentDeclarationModifiers
  :: DependentDeclaration expr
  -> Maybe ([DeclarationModifier], [DeclarationModifier])
invalidDependentDeclarationModifiers declaration
  | applications == canonical = Nothing
  | otherwise = Just (reverse applications, reverse canonical)
  where
    applications = dependentDeclarationModifierApplications declaration
    canonical = canonicalDeclarationModifierApplications applications

dependentDeclarationCandidate :: Expression -> Bool
dependentDeclarationCandidate = isJust . dependentDeclaration
