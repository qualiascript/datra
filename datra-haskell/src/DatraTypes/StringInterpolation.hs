{-# LANGUAGE LambdaCase #-}

-- | Declarative string interpolations. Syntax function bodies preserve control semantics
-- without evaluating their captures or interpolating source strings.
module StringInterpolation
  ( DeclarativeMatcherPlan (..)
  , IdentifierApplicationPattern (..), LiteralExpressionPattern (..)
  , LiteralExpressionPatternPart (..)
  , DependentSlot (..)
  , CaptureSlotTag
  , CaptureSlot
  , captureSlotOrdinal
  , DeclarativeCapture (..)
  , declarativeCaptureSlot
  , StringTemplateInterpolation (..)
  , declarationNameSegment
  , declarationBranchMatcherPlan
  , declarationBranchApplication
  , selectedDeclarationBranchApplication
  , literalExpressionPattern
  , captureDescriptor
  , declarationCaptureNames
  , declarationCaptureHeads
  ) where
import DatraLanguage.DependentDeclaration
  ( DependentDeclarationBranch
  , dependentDeclarationBranchHead
  , dependentDeclarationBranchOrdinal
  , dependentDeclarationBranchSimpleIdentifier
  , dependentDeclarationBranchTemplate
  )
import DatraLanguage.Scoping (declarationCaptureHeads, declarationCaptureNames)
import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST
import DatraLanguage.SlotIndex (SlotIndex, nextSlot, slotOffset, zeroSlot)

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
  { dependentSlotName :: Maybe (IdentifierExpression Expression)
  , dependentSlotTarget :: target
  }
  deriving (Eq, Show)

-- | Structural capture slot identity assigned once when compiling a declaration
-- branch template into its matcher plan. Backed by the shared phantom-tagged
-- 'SlotIndex' so capture positions cannot be confused with branch or binder
-- ordinals.
data CaptureSlotTag

type CaptureSlot = SlotIndex CaptureSlotTag

captureSlotOrdinal :: Integral n => CaptureSlot -> n
captureSlotOrdinal = slotOffset

data DeclarativeCapture
  = AnyExpressionCapture
  | TargetCapture CaptureSlot (DependentSlot Expression)
  deriving (Eq, Show)

declarativeCaptureSlot :: DeclarativeCapture -> CaptureSlot
declarativeCaptureSlot AnyExpressionCapture = zeroSlot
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
literalExpressionPattern = LiteralExpressionPattern . go zeroSlot
  where
    go _ [] = []
    go slot (TemplateLiteral literal : rest) =
      LiteralExpressionPatternLiteral literal : go slot rest
    go slot (TemplateInterpolation expressionValue : rest) =
      let descriptor = captureDescriptor expressionValue
          capture = TargetCapture slot descriptor
          part = case descriptor of
            DependentSlot _ (OptionalType _) ->
              LiteralExpressionPatternOptionalCapture capture
            _ -> LiteralExpressionPatternCapture capture
      in part : go (nextSlot slot) rest

declarationNameSegment
  :: StringTemplateInterpolation Expression -> Either Expression String
declarationNameSegment (TemplateLiteral literal) = Right literal
declarationNameSegment (TemplateInterpolation capture) = Left capture

captureDescriptor
  :: Expression
  -> DependentSlot Expression
captureDescriptor (SyntaxBoundary inner) = captureDescriptor inner
captureDescriptor (DependentArgument nameExpression (Just annotation)) =
  DependentSlot (Just nameExpression) annotation
captureDescriptor value = DependentSlot Nothing value
