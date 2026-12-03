-- | The single semantic view of declarations used by syntax rewriting,
-- evaluation, and AST-category capture.
module DatraLanguage.DependentDeclaration
  ( DependentDeclaration (..)
  , DependentDeclarationBranch
  , DeclarationModifier (..)
  , dependentDeclarationIsLet
  , dependentDeclarationIsDefinition
  , dependentDeclarationIsCanonicalValue
  , dependentDeclaration
  , dependentDeclarationBranches
  , dependentDeclarationHeadBranches
  , dependentDeclarationBranchHead
  , dependentDeclarationBranchOrdinal
  , dependentDeclarationBranchTemplate
  , dependentDeclarationBranchSimpleIdentifier
  , identifierExpressionBranches
  , dependentDeclarationCandidate
  , applyDeclarationModifier
  , invalidDependentDeclarationModifiers
  , dependentDeclarationNameExpression
  , dependentDeclarationNameFamilyExpression
  , dependentDeclarationWithImplementation
  , bindingNames
  ) where

import DatraLanguage.AST
import DatraLanguage.AST.Operator (operatorCanonicalSymbol)
import DatraLanguage.ConcreteSyntax (sourceSpace)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (mapMaybe)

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
  literalIdentifierName
    (dependentDeclarationBranchHead branch)

identifierExpressionBranches
  :: IdentifierExpression Expression
  -> [NonEmpty (StringTemplateInterpolation Expression)]
identifierExpressionBranches identifier = case identifier of
  IdentifierExpressionBody body ->
    mapMaybe NonEmpty.nonEmpty (identifierBranches body)
  where
    identifierBranches (AsciiStringLiteral name) =
      [[stringLiteral name]]
    identifierBranches (AtlasMap members) = identifierSequence members
    identifierBranches (MapSequence members) = identifierSequence members
    identifierBranches (EitherType left right) =
      identifierBranches left <> identifierBranches right
    identifierBranches (OptionalType present) =
      identifierBranches present <> [[]]
    identifierBranches (StringTemplate parts) =
      foldl appendTemplate [[]]
        (map interpolationBranches (NonEmpty.toList parts))
    identifierBranches identifierValue@(IdentifierExpression expressionValue) =
      case expressionValue of
        AsciiStringLiteral literal -> [[stringLiteral literal]]
        _ -> [[StringTemplateInterpolation identifierValue]]
    identifierBranches expressionValue =
      [[StringTemplateInterpolation expressionValue]]

    interpolationBranches interpolation = case interpolation of
      StringTemplateInterpolation (OptionalType present) ->
        [ [StringTemplateInterpolation present]
        , []
        ]
      _ -> [[interpolation]]

    appendTemplate prefixes suffixes =
      [ prefix <> suffix
      | prefix <- prefixes
      , suffix <- suffixes
      ]

    identifierSequence = foldl combine [[]] . map identifierBranches
    combine prefixes suffixes =
      [ join prefix suffix
      | prefix <- prefixes
      , suffix <- suffixes
      ]
    join [] suffix = suffix
    join prefix [] = prefix
    join prefix suffix =
      prefix <> [stringLiteral sourceSpace] <> suffix
    stringLiteral = StringTemplateInterpolation . AsciiStringLiteral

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
applyDeclarationModifier
  :: DeclarationModifier
  -> Expression
  -> Maybe Expression
applyDeclarationModifier modifier expressionValue = do
  declaration <- dependentDeclaration expressionValue
  let applications = dependentDeclarationModifierApplications declaration
        <> [modifier]
  pure (DeclarationExpression
    (withModifierApplications applications declaration))

invalidDependentDeclarationModifiers
  :: DependentDeclaration head implementation
  -> Maybe ([String], [String])
invalidDependentDeclarationModifiers declaration
  | dependentDeclarationIsValid declaration = Nothing
  | otherwise = Just
      ( map modifierName (reverse applications)
      , map modifierName (reverse (canonicalApplications applications))
      )
  where
    applications = dependentDeclarationModifierApplications declaration

withModifierApplications
  :: [DeclarationModifier]
  -> DependentDeclaration head implementation
  -> DependentDeclaration head implementation
withModifierApplications applications declaration = declaration
  { dependentDeclarationModifierApplications = applications }

canonicalApplications
  :: [DeclarationModifier]
  -> [DeclarationModifier]
canonicalApplications applications = filter (`elem` applications)
  [DeclarationVal, DeclarationDef, DeclarationLet]

modifierName :: DeclarationModifier -> String
modifierName = operatorCanonicalSymbol . declarationModifierOperator

dependentDeclarationCandidate :: Expression -> Bool
dependentDeclarationCandidate = maybe False (const True) . dependentDeclaration


dependentDeclarationNameExpression
  :: DependentDeclaration Expression implementation
  -> Expression
dependentDeclarationNameExpression declaration =
  identifierExpressionExpression (dependentDeclarationHead declaration)

dependentDeclarationNameFamilyExpression
  :: DependentDeclaration Expression implementation
  -> Expression
dependentDeclarationNameFamilyExpression =
  identifierHeadExpression . dependentDeclarationHead

identifierHeadExpression :: IdentifierExpression Expression -> Expression
identifierHeadExpression = identifierExpressionExpression

dependentDeclarationWithImplementation
  :: replacement
  -> DependentDeclaration head implementation
  -> DependentDeclaration head replacement
dependentDeclarationWithImplementation implementation declaration = declaration
  { dependentDeclarationImplementation = implementation }

-- Lexical binders include dependent arguments and parameters, not only
-- executable declarations. Keep name extraction independent of declaration
-- recognition so those concepts cannot silently widen one another.
bindingNames :: Expression -> [String]
bindingNames expressionValue = case expressionValue of
  DeclarationExpression declaration -> maybe []
    (pure . simpleIdentifierStringText)
    (literalIdentifierName (dependentDeclarationHead declaration))
  DependentArgument nameExpression _
    | Just (SimpleIdentifierString name) <-
        literalIdentifierName nameExpression -> [name]
  MapSpecification _ target -> bindingNames target
  OptionalType inner -> bindingNames inner
  _ -> []
