{-# LANGUAGE LambdaCase #-}

-- | Declarative string interpolations. Syntax function bodies preserve control semantics
-- without evaluating their captures or interpolating source strings.
module StringInterpolation
  ( DeclarativeMatcherPlan (..)
  , IdentifierApplicationPattern (..), LiteralExpressionPattern (..)
  , LiteralExpressionPatternPart (..)
  , DependentSlot (..)
  , CaptureSlot (..)
  , DeclarativeCapture (..)
  , declarativeCaptureSlot
  , StringTemplateInterpolation (..)
  , identifierExpressionMatchingBranches
  , declarationNameSegment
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
import Numeric.Natural (Natural)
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

-- | Structural capture slot identity assigned once when compiling a declaration
-- branch template into its matcher plan. Matches the evaluation identity used
-- by 'prepareDependentDeclarationBranchWith' without requiring stateful counters.
newtype CaptureSlot = CaptureSlot
  { captureSlotOrdinal :: Natural
  }
  deriving (Eq, Ord, Show)

data DeclarativeCapture
  = AnyExpressionCapture
  | TargetCapture CaptureSlot (DependentSlot Expression)
  deriving (Eq, Show)

declarativeCaptureSlot :: DeclarativeCapture -> CaptureSlot
declarativeCaptureSlot AnyExpressionCapture = CaptureSlot 0
declarativeCaptureSlot (TargetCapture slot _) = slot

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
  :: Maybe (DeclarationBranchProvider Expression)
  -> DependentDeclarationBranch
  -> [Expression]
  -> Expression
declarationBranchApplication provider branch captures = case
    (dependentDeclarationBranchSimpleIdentifier branch, captures) of
  (Just name, []) -> IdentifierReference name
  (Just name, [capture]) -> FunctionApplication (IdentifierReference name) capture
  _ -> selectedDeclarationBranchApplication provider branch captures

selectedDeclarationBranchApplication
  :: Maybe (DeclarationBranchProvider Expression)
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
literalExpressionPattern = LiteralExpressionPattern . go 0
  where
    go _ [] = []
    go nextSlot (StringTemplateInterpolation expressionValue : rest) =
      case expressionValue of
        AsciiStringLiteral literal ->
          LiteralExpressionPatternLiteral literal : go nextSlot rest
        -- Preserve the slot when its schema admits an omitted capture.
        _ ->
          let capture = TargetCapture (CaptureSlot nextSlot) (captureDescriptor expressionValue)
              part = case captureDescriptor expressionValue of
                DependentSlot _ (OptionalType _) ->
                  LiteralExpressionPatternOptionalCapture capture
                _ -> LiteralExpressionPatternCapture capture
          in part : go (nextSlot + 1) rest

-- | Retain exactly the alternatives whose literal components can consume the
-- requested identifier. Interpolations remain unevaluated wildcards here;
-- typed capture evaluation belongs to the later exact-selection phase.
identifierExpressionMatchingBranches
  :: IdentifierExpression Expression
  -> String
  -> [NonEmpty.NonEmpty (StringTemplateInterpolation Expression)]
identifierExpressionMatchingBranches identifier requested =
  filter
    (\branch -> matchesExactSkeleton declarationNameSegment
      (NonEmpty.toList branch) requested)
    (identifierExpressionBranches identifier)

declarationNameSegment
  :: StringTemplateInterpolation Expression -> Either Expression String
declarationNameSegment (StringTemplateInterpolation expressionValue) =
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
