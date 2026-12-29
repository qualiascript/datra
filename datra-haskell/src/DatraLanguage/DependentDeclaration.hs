-- | The single semantic view of declarations used by syntax rewriting,
-- evaluation, and AST-category capture.
module DatraLanguage.DependentDeclaration
  ( DependentDeclaration (..)
  , DependentDeclarationBody (..)
  , DependentDeclarationBranch
  , DeclarationModifier (..)
  , BlockDeclarationValidation (..)
  , dependentDeclarationIsLet
  , dependentDeclarationIsDefinition
  , dependentDeclarationIsRule
  , dependentDeclaration
  , validateBlockDeclaration
  , dependentDeclarationIsValidInBlock
  , dependentDeclarationBranches
  , dependentDeclarationHeadBranches
  , dependentDeclarationBranchHead
  , dependentDeclarationBranchOrdinal
  , dependentDeclarationBranchTemplate
  , identifierExpressionBranches
  , literalTemplateBranches
  , dependentDeclarationCandidate
  , addDeclarationModifier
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

-- | Result of validating a declaration at a block admission boundary.
data BlockDeclarationValidation
  = ValidBlockDeclaration
  | BlockDeclarationInvalidModifiers ![DeclarationModifier] ![DeclarationModifier]
  | BlockDeclarationNotAdmitted
  deriving (Eq, Show)

-- | Single block-admission validity authority: requires canonical modifier
-- order/uniqueness, a provided value ('DeclaredValue' or 'DeclaredTypedValue'),
-- and 'DeclarationDef' whenever a type annotation is present.
validateBlockDeclaration
  :: DependentDeclaration expr
  -> BlockDeclarationValidation
validateBlockDeclaration declaration
  | Just (written, canonical) <- invalidDependentDeclarationModifiers declaration =
      BlockDeclarationInvalidModifiers written canonical
  | otherwise = case dependentDeclarationBody declaration of
      DeclaredValue _ -> ValidBlockDeclaration
      DeclaredTypedValue _ _
        | dependentDeclarationIsDefinition declaration -> ValidBlockDeclaration
        | otherwise -> BlockDeclarationNotAdmitted
      DeclaredType _ -> BlockDeclarationNotAdmitted

dependentDeclarationIsValidInBlock :: DependentDeclaration expr -> Bool
dependentDeclarationIsValidInBlock declaration =
  validateBlockDeclaration declaration == ValidBlockDeclaration

-- | Record one modifier in the right-to-left order in which syntax expansion
-- applies it. Invalid order and repetition remain representable until the
-- declaration reaches its block boundary, where one diagnostic reports both
-- the written and canonical orders.
addDeclarationModifier
  :: DeclarationModifier
  -> DependentDeclaration expr
  -> DependentDeclaration expr
addDeclarationModifier modifier declaration =
  withModifierApplications
    (dependentDeclarationModifierApplications declaration <> [modifier])
    declaration

invalidDependentDeclarationModifiers
  :: DependentDeclaration expr
  -> Maybe ([DeclarationModifier], [DeclarationModifier])
invalidDependentDeclarationModifiers declaration
  | dependentDeclarationIsValid declaration = Nothing
  | otherwise = Just
      ( reverse applications
      , reverse (canonicalDeclarationModifierApplications applications)
      )
  where
    applications = dependentDeclarationModifierApplications declaration

withModifierApplications
  :: [DeclarationModifier]
  -> DependentDeclaration expr
  -> DependentDeclaration expr
withModifierApplications applications declaration = declaration
  { dependentDeclarationModifierApplications = applications }

dependentDeclarationCandidate :: Expression -> Bool
dependentDeclarationCandidate = isJust . dependentDeclaration
