-- | Declarative string interpolations. Syntax function bodies preserve control
-- semantics without evaluating their captures or interpolating source strings.
module StringInterpolation
  ( CaptureSlotTag
  , CaptureSlot
  , captureSlotOrdinal
  , DeclarativeCapture (..)
  , declarativeCaptureSlot
  , StringTemplateInterpolation (..)
  , declarationNameSegment
  , declarationBranchApplication
  , selectedDeclarationBranchApplication
  , captureSlotHead
  , declarationCaptureHeads
  ) where

import DatraLanguage.AST
import DatraLanguage.DependentDeclaration
  ( DependentDeclarationBranch
  , dependentDeclarationBranchHead
  , dependentDeclarationBranchOrdinal
  , dependentDeclarationBranchSimpleIdentifier
  )
import DatraLanguage.Scoping
  ( captureSlotHead
  , declarationCaptureHeads
  )
import DatraLanguage.SlotIndex (SlotIndex, slotOffset, zeroSlot)
import DatraTypes.Strings.Internal.Text (NonEmptyDatraString)

-- | Structural capture slot identity assigned once when compiling a declaration
-- branch template into its matcher. Backed by the shared phantom-tagged
-- 'SlotIndex' so capture positions cannot be confused with branch or binder
-- ordinals.
data CaptureSlotTag

type CaptureSlot = SlotIndex CaptureSlotTag

captureSlotOrdinal :: Integral n => CaptureSlot -> n
captureSlotOrdinal = slotOffset

data DeclarativeCapture
  = AnyExpressionCapture
  | TargetCapture CaptureSlot Expression
  deriving (Eq, Show)

declarativeCaptureSlot :: DeclarativeCapture -> CaptureSlot
declarativeCaptureSlot AnyExpressionCapture = zeroSlot
declarativeCaptureSlot (TargetCapture slot _) = slot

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
  DeclarationBranchApplication reference captures
  where
    reference = DeclarationBranchReference (dependentDeclarationBranchHead branch)
      (fromIntegral (dependentDeclarationBranchOrdinal branch)) provider

declarationNameSegment
  :: StringTemplateInterpolation Expression -> Either Expression NonEmptyDatraString
declarationNameSegment (TemplateLiteral literal) = Right literal
declarationNameSegment (TemplateInterpolation capture) = Left capture
