{-# LANGUAGE LambdaCase #-}

-- | Declarative string interpolations. Syntax function bodies preserve control semantics
-- without evaluating their captures or interpolating source strings.
module StringInterpolation
  ( DeclarativeMatcherPlan (..)
  , IdentifierApplicationPattern (..), LiteralExpressionPattern (..)
  , LiteralExpressionPatternPart (..)
  , DeclarativeCaptureSlot (..)
  , DeclarativeCapture (..)
  , StringInterpolationTemplate, StringTemplateInterpolation (..)
  , StringExpression (..)
  , TemplateSelection (..)
  , identifierExpressionMatchingBranches
  , declarationBranchMatcherPlan
  , declarationBranchCaptures
  , declarationBranchDescriptorExpression
  , declarationBranchApplication
  , literalExpressionPattern
  , declarationLiterals
  ) where
import DatraLanguage.DependentDeclaration
  ( DependentDeclarationBranch
  , dependentDeclaration
  , dependentDeclarationBranchSimpleIdentifier
  , dependentDeclarationBranchTemplate
  , identifierExpressionBranches
  )
import DatraLanguage.AST
import DatraTypes.Lookup (lookupValueFieldPosition)
import StringExpression
  ( StringExpression (..)
  , StringInterpolationTemplate
  , TemplateSelection (..)
  )
import StringInterpolation.Exact (matchesExactSkeleton)

data DeclarativeMatcherPlan
  = IdentifierApplicationMatcher IdentifierApplicationPattern
  | LiteralExpressionMatcher
      (LiteralExpressionPattern DeclarativeCaptureSlot)
  deriving (Eq, Show)

data IdentifierApplicationPattern = IdentifierApplicationPattern
  { identifierApplicationHead :: Expression
  , identifierApplicationOperand :: DeclarativeCaptureSlot
  }
  deriving (Eq, Show)

newtype LiteralExpressionPattern capture = LiteralExpressionPattern
  { literalExpressionPatternParts :: [LiteralExpressionPatternPart capture]
  }
  deriving (Eq, Show)

data LiteralExpressionPatternPart capture
  = LiteralExpressionPatternLiteral String
  | LiteralExpressionPatternCapture capture
  deriving (Eq, Show)

newtype DeclarativeCaptureSlot = DeclarativeCaptureSlot Int
  deriving (Eq, Ord, Show)

data DeclarativeCapture
  = AnyExpressionCapture
  | TargetCapture
      { declarativeCaptureName :: Maybe SimpleIdentifierString
      , declarativeCaptureTarget :: Expression
      }
  deriving (Eq, Show)

-- | Compile only the matching view of a declaration branch. The branch keeps
-- declaration identity; this matcher contains no implementation or scope
-- semantics and is safe to discard after candidate enumeration.
declarationBranchMatcherPlan
  :: DependentDeclarationBranch
  -> DeclarativeMatcherPlan
declarationBranchMatcherPlan branch =
  case dependentDeclarationBranchSimpleIdentifier branch of
    Just name -> IdentifierApplicationMatcher
      (IdentifierApplicationPattern
        (IdentifierReference name)
        (DeclarativeCaptureSlot 0))
    Nothing -> LiteralExpressionMatcher
      (literalExpressionPattern
        (dependentDeclarationBranchTemplate branch))

declarationBranchCaptures
  :: DependentDeclarationBranch
  -> [DeclarativeCapture]
declarationBranchCaptures branch =
  case dependentDeclarationBranchSimpleIdentifier branch of
    Just _ -> [AnyExpressionCapture]
    Nothing ->
      [ captureDescriptor expressionValue
      | StringTemplateInterpolation expressionValue <-
          dependentDeclarationBranchTemplate branch
      , case expressionValue of
          AsciiStringLiteral {} -> False
          _ -> True
      ]

-- | The existing callable surface of a declaration branch. Simple names are
-- ordinary identifier references. Dependent templates resolve their branch
-- descriptor through the ordinary lookup row and project its value.
declarationBranchDescriptorExpression
  :: DependentDeclarationBranch
  -> Expression
declarationBranchDescriptorExpression branch =
  case dependentDeclarationBranchSimpleIdentifier branch of
    Just name -> IdentifierReference name
    Nothing -> MapAccess
      (MapAccess
        (Lookup (StringTemplate
          (dependentDeclarationBranchTemplate branch)))
        (EllipsisNatural 0))
      (EllipsisNatural lookupValueFieldPosition)

-- | Apply a branch descriptor to the raw expressions selected by matching.
-- Captures remain AST here; their schemas constrain candidate selection but
-- do not change their transport representation.
declarationBranchApplication
  :: DependentDeclarationBranch
  -> [Expression]
  -> Expression
declarationBranchApplication branch captures = case captures of
  [] -> descriptor
  [capture] -> FunctionApplication descriptor capture
  _ -> FunctionApplication descriptor (AtlasMap captures)
  where
    descriptor = declarationBranchDescriptorExpression branch

literalExpressionPattern
  :: [StringTemplateInterpolation Expression]
  -> LiteralExpressionPattern DeclarativeCaptureSlot
literalExpressionPattern = LiteralExpressionPattern . snd . foldl part (0, [])
  where
    part (slot, parts) (StringTemplateInterpolation expressionValue) =
      case expressionValue of
        AsciiStringLiteral literal ->
          (slot, parts <> [LiteralExpressionPatternLiteral literal])
        _ ->
          ( slot + 1
          , parts <>
              [LiteralExpressionPatternCapture (DeclarativeCaptureSlot slot)]
          )

-- | Retain exactly the alternatives whose literal components can consume the
-- requested identifier. Interpolations remain unevaluated wildcards here;
-- typed capture evaluation belongs to the later exact-selection phase.
identifierExpressionMatchingBranches
  :: IdentifierExpression Expression
  -> String
  -> [[StringTemplateInterpolation Expression]]
identifierExpressionMatchingBranches identifier requested =
  filter (\branch -> matchesExactSkeleton view branch requested)
    (identifierExpressionBranches identifier)
  where
    view (StringTemplateInterpolation expressionValue) =
      case expressionValue of
        AsciiStringLiteral literal -> Right literal
        capture -> Left capture

captureDescriptor
  :: Expression
  -> DeclarativeCapture
captureDescriptor (SyntaxBoundary inner) = captureDescriptor inner
captureDescriptor (DependentArgument nameExpression (Just annotation))
  | Just name <- literalIdentifierName nameExpression =
      TargetCapture (Just name) annotation
captureDescriptor value = TargetCapture Nothing value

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
