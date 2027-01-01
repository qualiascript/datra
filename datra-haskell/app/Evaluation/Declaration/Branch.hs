-- | Template-branch preparation for dependent declarations.
-- Every @%expr@ interpolation in a declaration head remains a capture slot
-- (binding @it@ even when @expr@ evaluates to a singleton), while literal
-- segments are validated and coalesced through 'Strings.compileStringTemplate'.
module Evaluation.Declaration.Branch
  ( prepareDependentSlotWith
  , prepareDependentDeclarationBranchWith
  , prepareDependentDeclarationBranchWithSlots
  , buildPreparedBranchCache
  ) where

import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (StateT, runStateT, state)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (fromMaybe)
import DatraLanguage.AST
  ( Expression
  , StringTemplateInterpolation (..)
  )
import DatraLanguage.SlotIndex (atSlot, indexedSlots, nextSlot, zeroSlot)
import DatraTypes
  ( InterpretedValue
  , InterpretingError (AmbiguousStringTemplate)
  , PreparedBranchCache
  , PreparedDependentDeclaration (..)
  , PreparedDependentSlot
  , makePreparedBranchCache
  , preparedDependentSlotPositionalDomain
  , preparedDependentSlotTarget
  , SlotBinding (UnnamedSlot)
  , extractSlotFromValue
  , prepareDependentSlot
  )
import DatraTypes.Evaluation (Interpreter)
import DatraTypes.Strings qualified as Strings
import StringInterpolation
  ( CaptureSlot
  , captureSlotHead
  )

prepareDependentSlotWith
  :: Interpreter
  -> Expression
  -> Either InterpretingError PreparedDependentSlot
prepareDependentSlotWith evaluate expressionValue = do
  evaluated <- evaluate expressionValue
  case captureSlotHead expressionValue of
    Nothing -> pure (prepareDependentSlot Nothing UnnamedSlot evaluated)
    Just nameExpr -> case extractSlotFromValue evaluated of
      Just (binding, target, _) ->
        pure (prepareDependentSlot (Just nameExpr) binding target)
      Nothing -> Left AmbiguousStringTemplate

prepareDependentDeclarationBranchWith
  :: (CaptureSlot -> Interpreter)
  -> NonEmpty (StringTemplateInterpolation Expression)
  -> Either InterpretingError PreparedDependentDeclaration
prepareDependentDeclarationBranchWith evaluateTarget =
  prepareDependentDeclarationBranchWithSlots
    (\slot -> prepareDependentSlotWith (evaluateTarget slot))

prepareDependentDeclarationBranchWithSlots
  :: (CaptureSlot -> Expression -> Either InterpretingError PreparedDependentSlot)
  -> NonEmpty (StringTemplateInterpolation Expression)
  -> Either InterpretingError PreparedDependentDeclaration
prepareDependentDeclarationBranchWithSlots evaluateSlot parts = do
  (compiled, (_, revCaptures)) <- runStateT (Strings.compileStringTemplate classify parts) (zeroSlot, [])
  case (compiled, reverse revCaptures) of
    (Strings.StaticTemplateLiteral (Just literal), []) ->
      Right (LiteralDeclarationBranch literal)
    (Strings.StaticTemplateLiteral Nothing, []) ->
      Left Strings.emptyIdentifierError
    (Strings.ParameterizedTemplate template, first : rest) ->
      Right (ParameterizedDeclarationBranch (first :| rest) template)
    _ -> Left Strings.emptyIdentifierError
  where
    classify
      :: StringTemplateInterpolation Expression
      -> StateT (CaptureSlot, [PreparedDependentSlot]) (Either InterpretingError)
          (Strings.TemplatePiece InterpretedValue)
    classify (TemplateLiteral literal) =
      pure (Strings.TemplateLiteralPiece (Just literal))
    classify (TemplateInterpolation value) = do
      slot <- state (\(s, cs) -> (s, (nextSlot s, cs)))
      capture <- lift (evaluateSlot slot value)
      state (\(s, cs) -> ((), (s, capture : cs)))
      pure (Strings.TemplateCapturePiece
        (preparedDependentSlotTarget capture)
        (preparedDependentSlotPositionalDomain capture))

-- | Build an individually-lazy per-slot and whole-branch preparation cache.
-- Demanding slot @i@ evaluates only slot @i@'s target; demanding the whole
-- branch reuses those exact slot thunks without re-evaluating any target.
buildPreparedBranchCache
  :: (CaptureSlot -> Interpreter)
  -> NonEmpty (StringTemplateInterpolation Expression)
  -> PreparedBranchCache
buildPreparedBranchCache evaluateTarget parts =
  let slotExprs = [expr | TemplateInterpolation expr <- NonEmpty.toList parts]
      slotThunks =
        [ prepareDependentSlotWith (evaluateTarget slot) expr
        | (slot, expr) <- indexedSlots slotExprs
        ]
      prepared = prepareDependentDeclarationBranchWithSlots
        (\slot expr -> fromMaybe (prepareDependentSlotWith (evaluateTarget slot) expr)
          (atSlot slot slotThunks))
        parts
  in makePreparedBranchCache slotThunks prepared
