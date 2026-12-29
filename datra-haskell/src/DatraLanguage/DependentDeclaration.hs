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

-- | One alternative of a dependent declaration head. The constructor remains
-- private so the owner, ordinal, and total branch template can only be created
-- together by 'dependentDeclarationBranches'.
data DependentDeclarationBranch = DependentDeclarationBranch
  Expression
  !BranchIndex
  (NonEmpty (StringTemplateInterpolation Expression))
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
  [ DependentDeclarationBranch headExpression idx template
  | (idx, template) <- indexedSlots (identifierExpressionBranches headExpression)
  ]

dependentDeclarationBranchHead
  :: DependentDeclarationBranch
  -> Expression
dependentDeclarationBranchHead
    (DependentDeclarationBranch headExpression _ _) =
  headExpression

dependentDeclarationBranchOrdinal :: DependentDeclarationBranch -> BranchIndex
dependentDeclarationBranchOrdinal
    (DependentDeclarationBranch _ ordinal _) =
  ordinal

dependentDeclarationBranchTemplate
  :: DependentDeclarationBranch
  -> NonEmpty (StringTemplateInterpolation Expression)
dependentDeclarationBranchTemplate
    (DependentDeclarationBranch _ _ template) = template

identifierExpressionBranches
  :: Expression
  -> [NonEmpty (StringTemplateInterpolation Expression)]
identifierExpressionBranches =
  mapMaybe (NonEmpty.nonEmpty . coalesceLiterals) . identifierBranches
  where
    identifierBranches (LiteralTemplate part) =
      templatePartBranches part
    identifierBranches (EitherType left right) =
      identifierBranches left <> identifierBranches right
    identifierBranches (OptionalType present) =
      identifierBranches present <> [[]]
    identifierBranches (StringTemplate body) =
      [stringTemplateBodySegments body]
    identifierBranches (IdentifierExpression inner)
      | isStructuralHead inner = identifierBranches inner
      | otherwise = [[TemplateInterpolation (IdentifierExpression inner)]]
    identifierBranches expressionValue =
      [[TemplateInterpolation expressionValue]]

    isStructuralHead expr = case expr of
      LiteralTemplate {} -> True
      StringTemplate {} -> True
      EitherType {} -> True
      OptionalType {} -> True
      IdentifierExpression {} -> True
      _ -> False

literalTemplateBranches
  :: LiteralTemplatePart Expression
  -> [NonEmpty (StringTemplateInterpolation Expression)]
literalTemplateBranches =
  mapMaybe (NonEmpty.nonEmpty . coalesceLiterals) . templatePartBranches

templatePartBranches
  :: LiteralTemplatePart Expression
  -> [[StringTemplateInterpolation Expression]]
templatePartBranches part = case part of
  LiteralTemplateLiteral name ->
    [[TemplateLiteral literal | Just literal <- [nonEmptyFromText name]]]
  LiteralTemplateCapture expressionValue ->
    [[TemplateInterpolation expressionValue]]
  LiteralTemplateSequence parts ->
    joinBranchSequences (map templatePartBranches (NonEmpty.toList parts))
  LiteralTemplateEither left right ->
    templatePartBranches left <> templatePartBranches right
  LiteralTemplateOptional present ->
    templatePartBranches present <> [[]]

sourceSpaceDatra :: NonEmptyDatraString
sourceSpaceDatra = fromByte sourceSpaceByte

joinBranchSequences
  :: [[[StringTemplateInterpolation Expression]]]
  -> [[StringTemplateInterpolation Expression]]
joinBranchSequences = foldl combine [[]]
  where
    combine prefixes suffixes =
      [ join prefix suffix
      | prefix <- prefixes
      , suffix <- suffixes
      ]
    join [] suffix = suffix
    join prefix [] = prefix
    join prefix suffix =
      prefix <> [TemplateLiteral sourceSpaceDatra] <> suffix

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
