-- | The single semantic view of declarations used by syntax rewriting,
-- evaluation, and AST-category capture.
module DatraLanguage.DependentDeclaration
  ( DependentDeclaration (..)
  , DependentDeclarationBranch
  , DeclarationModifier (..)
  , dependentDeclarationIsLet
  , dependentDeclarationIsDefinition
  , dependentDeclarationIsRule
  , dependentDeclaration
  , dependentDeclarationBranches
  , dependentDeclarationHeadBranches
  , dependentDeclarationBranchHead
  , dependentDeclarationBranchOrdinal
  , dependentDeclarationBranchTemplate
  , dependentDeclarationBranchSimpleIdentifier
  , identifierExpressionBranches
  , literalTemplateBranches
  , dependentDeclarationCandidate
  , addDeclarationModifier
  , invalidDependentDeclarationModifiers
  , dependentDeclarationNameExpression
  , dependentDeclarationWithImplementation
  ) where

import DatraLanguage.AST
import DatraLanguage.ConcreteSyntax (sourceSpace)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (fromJust, mapMaybe)
import DatraTypes.Strings.Internal.Text
  ( NonEmptyDatraString
  , nonEmptyFromText
  , nonEmptyStringToText
  )

-- | One alternative of a dependent declaration head. The constructor remains
-- private so the owner, ordinal, and total branch template can only be created
-- together by 'dependentDeclarationBranches'.
data DependentDeclarationBranch = DependentDeclarationBranch
  (IdentifierExpression Expression)
  Int
  (NonEmpty (StringTemplateInterpolation Expression))
  deriving (Eq, Show)

dependentDeclarationBranches
  :: DependentDeclaration Expression Expression
  -> [DependentDeclarationBranch]
dependentDeclarationBranches = dependentDeclarationHeadBranches
  . dependentDeclarationHead

dependentDeclarationHeadBranches
  :: IdentifierExpression Expression
  -> [DependentDeclarationBranch]
dependentDeclarationHeadBranches headExpression = zipWith
  (DependentDeclarationBranch headExpression)
  [0 ..]
  (identifierExpressionBranches headExpression)

dependentDeclarationBranchHead
  :: DependentDeclarationBranch
  -> IdentifierExpression Expression
dependentDeclarationBranchHead
    (DependentDeclarationBranch headExpression _ _) =
  headExpression

dependentDeclarationBranchOrdinal :: DependentDeclarationBranch -> Int
dependentDeclarationBranchOrdinal
    (DependentDeclarationBranch _ ordinal _) =
  ordinal

dependentDeclarationBranchTemplate
  :: DependentDeclarationBranch
  -> NonEmpty (StringTemplateInterpolation Expression)
dependentDeclarationBranchTemplate
    (DependentDeclarationBranch _ _ template) = template

dependentDeclarationBranchSimpleIdentifier
  :: DependentDeclarationBranch
  -> Maybe SimpleIdentifierString
dependentDeclarationBranchSimpleIdentifier branch =
  case dependentDeclarationBranchHead branch of
    IdentifierExpressionBody (StringTemplate body) ->
      SimpleIdentifierString . nonEmptyStringToText <$> (staticStringTemplate body >>= id)
    _ -> Nothing

identifierExpressionBranches
  :: IdentifierExpression Expression
  -> [NonEmpty (StringTemplateInterpolation Expression)]
identifierExpressionBranches identifier = case identifier of
  IdentifierExpressionBody body ->
    mapMaybe (NonEmpty.nonEmpty . coalesceLiterals) (identifierBranches body)
  where
    identifierBranches (LiteralTemplate part) =
      templatePartBranches part
    identifierBranches (AtlasMap members) = identifierSequence members
    identifierBranches (MapSequence members) = identifierSequence members
    identifierBranches (EitherType left right) =
      identifierBranches left <> identifierBranches right
    identifierBranches (OptionalType present) =
      identifierBranches present <> [[]]
    identifierBranches (StringTemplate body) =
      [stringTemplateBodySegments body]
    identifierBranches identifierValue@(IdentifierExpression expressionValue) =
      case expressionValue of
        StringTemplate body
          | Just (Just literal) <- staticStringTemplate body -> [[TemplateLiteral literal]]
        _ -> [[TemplateInterpolation identifierValue]]
    identifierBranches expressionValue =
      [[TemplateInterpolation expressionValue]]

    identifierSequence = joinBranchSequences . map identifierBranches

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
sourceSpaceDatra = fromJust (nonEmptyFromText sourceSpace)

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

-- A declaration is an inferred assignment in block position. Identifier
-- annotations and dependent arguments remain expressions until an explicit
-- assignment gives them a value.
dependentDeclaration :: Expression -> Maybe (DependentDeclaration Expression Expression)
dependentDeclaration = declaration
  where
    declaration (DeclarationExpression semantic) = Just semantic
    declaration (SyntaxBoundary value) = declaration value
    declaration
        (MapSpecification given (DependentArgument name Nothing)) =
      Just (makeDeclaration name given)
    declaration _ = Nothing

    makeDeclaration headValue implementation =
      DependentDeclaration
        headValue [] implementation

-- | Record one modifier in the right-to-left order in which syntax expansion
-- applies it. Invalid order and repetition remain representable until the
-- declaration reaches its block boundary, where one diagnostic reports both
-- the written and canonical orders.
addDeclarationModifier
  :: DeclarationModifier
  -> DependentDeclaration head implementation
  -> DependentDeclaration head implementation
addDeclarationModifier modifier declaration =
  withModifierApplications
    (dependentDeclarationModifierApplications declaration <> [modifier])
    declaration

invalidDependentDeclarationModifiers
  :: DependentDeclaration head implementation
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
  -> DependentDeclaration head implementation
  -> DependentDeclaration head implementation
withModifierApplications applications declaration = declaration
  { dependentDeclarationModifierApplications = applications }

dependentDeclarationCandidate :: Expression -> Bool
dependentDeclarationCandidate = maybe False (const True) . dependentDeclaration

dependentDeclarationNameExpression
  :: DependentDeclaration Expression implementation
  -> Expression
dependentDeclarationNameExpression declaration =
  identifierExpressionExpression (dependentDeclarationHead declaration)

dependentDeclarationWithImplementation
  :: replacement
  -> DependentDeclaration head implementation
  -> DependentDeclaration head replacement
dependentDeclarationWithImplementation implementation declaration = declaration
  { dependentDeclarationImplementation = implementation }
