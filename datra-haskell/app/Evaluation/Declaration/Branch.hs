-- | Template-branch preparation for dependent declarations.
-- Every @%expr@ interpolation in a declaration head remains a capture slot
-- (binding @it@ even when @expr@ evaluates to a singleton), while literal
-- segments are validated and coalesced through 'Strings.compileStringTemplate'.
module Evaluation.Declaration.Branch
  ( prepareDependentSlotWith
  , prepareDependentDeclarationBranchWith
  , prepareDependentDeclarationBranchWithSlots
  ) where

import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (StateT, runStateT, state)
import Data.List.NonEmpty (NonEmpty (..))
import DatraLanguage.AST
  ( Expression
  , StringTemplateInterpolation (..)
  , requiredIdentifierExpression
  )
import DatraLanguage.SlotIndex (SlotIndex, nextSlot, slotOffset, zeroSlot)
import DatraTypes
  ( InterpretedValue
  , InterpretingError (AmbiguousStringTemplate)
  , PreparedDependentDeclaration (..)
  , PreparedDependentSlot
      ( preparedDependentSlotPositionalDomain
      , preparedDependentSlotTarget
      )
  , SlotBinding (UnnamedSlot)
  , evaluateStaticIdentifierName
  , makeSlotBinding
  , prepareDependentSlot
  )
import DatraTypes.Evaluation (Interpreter)
import DatraTypes.Strings qualified as Strings
import Numeric.Natural (Natural)
import StringInterpolation (DependentSlot (DependentSlot), captureDescriptor)

prepareDependentSlotWith
  :: Interpreter
  -> DependentSlot Expression
  -> Either InterpretingError PreparedDependentSlot
prepareDependentSlotWith evaluate (DependentSlot mNameExpr expressionValue) = do
  schema <- evaluate expressionValue
  binding <- case mNameExpr of
    Nothing -> pure UnnamedSlot
    Just nameExpr -> do
      let (stripped, optional) = case requiredIdentifierExpression nameExpr of
            Just present -> (present, True)
            Nothing -> (nameExpr, False)
      mBinder <- evaluateStaticIdentifierName evaluate stripped
      binder <- maybe (Left AmbiguousStringTemplate) Right mBinder
      makeSlotBinding optional (Just binder)
  pure (prepareDependentSlot mNameExpr binding schema)

prepareDependentDeclarationBranchWith
  :: (Natural -> Interpreter)
  -> NonEmpty (StringTemplateInterpolation Expression)
  -> Either InterpretingError PreparedDependentDeclaration
prepareDependentDeclarationBranchWith evaluateTarget =
  prepareDependentDeclarationBranchWithSlots
    (\index -> prepareDependentSlotWith (evaluateTarget index))

prepareDependentDeclarationBranchWithSlots
  :: (Natural -> DependentSlot Expression -> Either InterpretingError PreparedDependentSlot)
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
      -> StateT (SlotIndex (), [PreparedDependentSlot]) (Either InterpretingError)
          (Strings.TemplatePiece InterpretedValue)
    classify (TemplateLiteral literal) =
      Strings.TemplateLiteralPiece <$> lift (Strings.validateDatraString literal)
    classify (TemplateInterpolation value) = do
      slot <- state (\(s, cs) -> (s, (nextSlot s, cs)))
      capture <- lift (evaluateSlot (slotOffset slot) (captureDescriptor value))
      state (\(s, cs) -> ((), (s, capture : cs)))
      pure (Strings.TemplateCapturePiece
        (preparedDependentSlotTarget capture)
        (preparedDependentSlotPositionalDomain capture))
