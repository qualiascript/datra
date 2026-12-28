{-# LANGUAGE LambdaCase #-}

-- | Declarative string interpolations. Syntax function bodies preserve control semantics
-- without evaluating their captures or interpolating source strings.
module StringInterpolation
  ( DeclarativeMatcherPlan (..)
  , IdentifierApplicationPattern (..), LiteralExpressionPattern (..)
  , LiteralExpressionPatternPart (..)
  , DependentBindingKind (..)
  , DependentSlotHeader (..)
  , DependentSlot
  , unnamedCaptureSlot
  , namedCaptureSlot
  , dependentSlotHeader
  , dependentSlotTarget
  , dependentSlotName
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
  , declarationCaptureHeads
  ) where
import DatraLanguage.DependentDeclaration
  ( DependentDeclarationBranch
  , dependentDeclarationBranchHead
  , dependentDeclarationBranchOrdinal
  , dependentDeclarationBranchSimpleIdentifier
  , dependentDeclarationBranchTemplate
  )
import DatraLanguage.Scoping
  ( DependentBindingKind (..)
  , captureSlotParts
  , declarationCaptureHeads
  )
import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST
import DatraTypes.Strings.Internal.Text
  ( NonEmptyDatraString
  , nonEmptyStringToText
  )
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
  deriving (Eq, Show)

-- | Header of a declaration interpolation slot: unnamed captures carry no
-- binding kind, while named captures distinguish @:@ (type annotation) from
-- @:=@ (value binding).
data DependentSlotHeader
  = UnnamedCaptureSlot
  | NamedCaptureSlot !(IdentifierExpression Expression) !DependentBindingKind
  deriving (Eq, Show)

-- | Opaque dependency-bearing part of a declaration interpolation.
-- Matching, evaluation, and later argument-schema compilation all consume the
-- same validated slot descriptor rather than rediscovering a binder from
-- rendered text.
data DependentSlot target = DependentSlot
  { dependentSlotHeader :: !DependentSlotHeader
  , dependentSlotTarget :: target
  }
  deriving (Eq, Show)

unnamedCaptureSlot :: target -> DependentSlot target
unnamedCaptureSlot = DependentSlot UnnamedCaptureSlot

namedCaptureSlot
  :: IdentifierExpression Expression
  -> DependentBindingKind
  -> target
  -> DependentSlot target
namedCaptureSlot name bindingKind =
  DependentSlot (NamedCaptureSlot name bindingKind)

dependentSlotName :: DependentSlot target -> Maybe (IdentifierExpression Expression)
dependentSlotName slot = case dependentSlotHeader slot of
  UnnamedCaptureSlot -> Nothing
  NamedCaptureSlot name _ -> Just name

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
      LiteralExpressionPatternLiteral (nonEmptyStringToText literal) : go slot rest
    go slot (TemplateInterpolation expressionValue : rest) =
      let capture = TargetCapture slot (captureDescriptor expressionValue)
      in LiteralExpressionPatternCapture capture : go (nextSlot slot) rest

declarationNameSegment
  :: StringTemplateInterpolation Expression -> Either Expression NonEmptyDatraString
declarationNameSegment (TemplateLiteral literal) = Right literal
declarationNameSegment (TemplateInterpolation capture) = Left capture

captureDescriptor
  :: Expression
  -> DependentSlot Expression
captureDescriptor value = case captureSlotParts value of
  Just (nameExpression, bindingKind, target) ->
    namedCaptureSlot nameExpression bindingKind target
  Nothing -> unnamedCaptureSlot value
