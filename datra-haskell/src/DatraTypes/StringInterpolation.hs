{-# LANGUAGE LambdaCase #-}

-- | Declarative string interpolations. Syntax function bodies preserve control semantics
-- without evaluating their captures or interpolating source strings.
module StringInterpolation
  ( DeclarativeMatcherPlan (..)
  , IdentifierApplicationPattern (..), LiteralExpressionPattern (..)
  , LiteralExpressionPatternPart (..)
  , DependentSlot (..)
  , DeclarativeCapture (..)
  , StringTemplateInterpolation (..)
  , identifierExpressionMatchingBranches
  , declarationBranchMatcherPlan
  , declarationBranchApplication
  , selectedDeclarationBranchApplication
  , literalExpressionPattern
  , captureDescriptor
  , declarationCaptureNames
  , declarationLiterals
  ) where
import DatraLanguage.DependentDeclaration
  ( DependentDeclarationBranch
  , dependentDeclaration
  , dependentDeclarationBranchHead
  , dependentDeclarationBranchOrdinal
  , dependentDeclarationBranchSimpleIdentifier
  , dependentDeclarationBranchTemplate
  , identifierExpressionBranches
  )
import Data.List (nub)
import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST
import StringInterpolation.Exact (matchesExactSkeleton)

data DeclarativeMatcherPlan capture
  = IdentifierApplicationMatcher (IdentifierApplicationPattern capture)
  | LiteralExpressionMatcher
      (LiteralExpressionPattern capture)
  deriving (Eq, Show)

data IdentifierApplicationPattern capture = IdentifierApplicationPattern
  { identifierApplicationHead :: Expression
  , identifierApplicationOperand :: capture
  }
  deriving (Eq, Show)

newtype LiteralExpressionPattern capture = LiteralExpressionPattern
  { literalExpressionPatternParts :: [LiteralExpressionPatternPart capture]
  }
  deriving (Eq, Show)

data LiteralExpressionPatternPart capture
  = LiteralExpressionPatternLiteral String
  | LiteralExpressionPatternCapture capture
  | LiteralExpressionPatternOptionalCapture capture
  deriving (Eq, Show)

-- | The common dependency-bearing part of a declaration interpolation.
-- Matching, evaluation, and later argument-schema compilation all consume the
-- same named target rather than rediscovering a binder from rendered text.
data DependentSlot target = DependentSlot
  { dependentSlotName :: Maybe SimpleIdentifierString
  , dependentSlotTarget :: target
  }
  deriving (Eq, Show)

data DeclarativeCapture
  = AnyExpressionCapture
  | TargetCapture (DependentSlot Expression)
  deriving (Eq, Show)

-- | Compile only the matching view of a declaration branch. The branch keeps
-- declaration identity; this matcher contains no implementation or scope
-- semantics and is safe to discard after candidate enumeration.
declarationBranchMatcherPlan
  :: DependentDeclarationBranch
  -> DeclarativeMatcherPlan DeclarativeCapture
declarationBranchMatcherPlan branch =
  case dependentDeclarationBranchSimpleIdentifier branch of
    Just name -> IdentifierApplicationMatcher
      (IdentifierApplicationPattern
        (IdentifierReference name)
        AnyExpressionCapture)
    Nothing -> LiteralExpressionMatcher
      (literalExpressionPattern
        (NonEmpty.toList (dependentDeclarationBranchTemplate branch)))

-- | Apply the selected declaration branch to the raw expressions from matching.
-- Captures remain AST here; their schemas constrain candidate selection but
-- do not change their transport representation.
declarationBranchApplication
  :: Maybe Expression
  -> DependentDeclarationBranch
  -> [Expression]
  -> Expression
declarationBranchApplication provider branch captures = case
    (dependentDeclarationBranchSimpleIdentifier branch, captures) of
  (Just name, []) -> IdentifierReference name
  (Just name, [capture]) -> FunctionApplication (IdentifierReference name) capture
  _ -> selectedDeclarationBranchApplication provider branch captures

selectedDeclarationBranchApplication
  :: Maybe Expression
  -> DependentDeclarationBranch
  -> [Expression]
  -> Expression
selectedDeclarationBranchApplication provider branch captures =
  case captures of
    [] -> DeclarationBranchExpression reference
    _ -> DeclarationBranchApplication reference captures
  where
    reference = DeclarationBranchReference (dependentDeclarationBranchHead branch)
      (fromIntegral (dependentDeclarationBranchOrdinal branch)) provider

literalExpressionPattern
  :: [StringTemplateInterpolation Expression]
  -> LiteralExpressionPattern DeclarativeCapture
literalExpressionPattern = LiteralExpressionPattern . foldMap part
  where
    part (StringTemplateInterpolation expressionValue) =
      case expressionValue of
        AsciiStringLiteral literal ->
          [LiteralExpressionPatternLiteral literal]
        -- TODO: Audit the special handling of `?` in string templates.
        -- Check whether the evaluated schema can own omission while
        -- preserving the difference between an absent part and an empty slot.
        _ -> case captureDescriptor expressionValue of
          slot@(DependentSlot _ (OptionalType _)) ->
            [LiteralExpressionPatternOptionalCapture (TargetCapture slot)]
          slot -> [LiteralExpressionPatternCapture (TargetCapture slot)]

-- | Retain exactly the alternatives whose literal components can consume the
-- requested identifier. Interpolations remain unevaluated wildcards here;
-- typed capture evaluation belongs to the later exact-selection phase.
identifierExpressionMatchingBranches
  :: IdentifierExpression Expression
  -> String
  -> [NonEmpty.NonEmpty (StringTemplateInterpolation Expression)]
identifierExpressionMatchingBranches identifier requested =
  filter
    (\branch -> matchesExactSkeleton view
      (NonEmpty.toList branch) requested)
    (identifierExpressionBranches identifier)
  where
    view (StringTemplateInterpolation expressionValue) =
      case expressionValue of
        AsciiStringLiteral literal -> Right literal
        capture -> Left capture

captureDescriptor
  :: Expression
  -> DependentSlot Expression
captureDescriptor (SyntaxBoundary inner) = captureDescriptor inner
captureDescriptor (DependentArgument nameExpression (Just annotation))
  | Just name <- literalIdentifierName nameExpression =
      DependentSlot (Just name) annotation
captureDescriptor value = DependentSlot Nothing value

declarationCaptureNames :: IdentifierExpression Expression -> [SimpleIdentifierString]
declarationCaptureNames headExpression = nub
  [ identifier
  | template <- identifierExpressionBranches headExpression
  , StringTemplateInterpolation value <- NonEmpty.toList template
  , Just identifier <- [dependentSlotName (captureDescriptor value)]
  ]

-- Literal alternatives of a named type can be spelled as keywords in an AST
-- pattern, while ordinary application keeps their $identifier value spelling.
declarationLiterals :: [Expression] -> String -> [String]
declarationLiterals declarations typeName = concatMap declaration declarations
  where
    declaration dependent
      | Just semantic <- dependentDeclaration dependent
      , Just (SimpleIdentifierString name) <-
          literalIdentifierName (dependentDeclarationHead semantic)
      , name == typeName = literals
          (dependentDeclarationImplementation semantic)
    declaration _ = []
    literals (AsciiStringLiteral text) = [text]
    literals (EitherType a b) = literals a <> literals b
    literals _ = []
