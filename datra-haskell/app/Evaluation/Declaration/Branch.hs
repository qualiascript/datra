-- | Template-branch preparation for dependent declarations.
-- Every @%expr@ interpolation in a declaration head remains a capture slot
-- (binding @it@ even when @expr@ evaluates to a singleton), while literal
-- segments are validated and coalesced through 'Strings.compileStringTemplate'.
module Evaluation.Declaration.Branch
  ( prepareDependentSlotWith
  , prepareDependentDeclarationBranchWith
  , prepareDependentDeclarationBranchWithSlots
  ) where

import Control.Monad (when)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (StateT, runStateT, state)
import Data.List.NonEmpty (NonEmpty (..))
import DatraLanguage.AST
  ( Expression
  , StringTemplateInterpolation (..)
  , requiredIdentifierExpression
  )
import DatraTypes
  ( InterpretedValue
  , InterpretingError
  , PreparedDependentDeclaration (..)
  , PreparedDependentSlot
      ( preparedDependentSlotPositionalDomain
      , preparedDependentSlotTarget
      )
  , evaluateStaticIdentifierName
  , prepareDependentSlot
  , requirePublicOptionalBinder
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
  slotName <- traverse evaluateSlotName mNameExpr
  pure (prepareDependentSlot (slotName >>= id) schema)
  where
    evaluateSlotName nameExpr = do
      let (stripped, isOptional) = case requiredIdentifierExpression nameExpr of
            Just present -> (present, True)
            Nothing -> (nameExpr, False)
      mBinder <- evaluateStaticIdentifierName evaluate stripped
      when isOptional (maybe (Right ()) requirePublicOptionalBinder mBinder)
      pure mBinder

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
  (compiled, (_, revCaptures)) <- runStateT (Strings.compileStringTemplate classify parts) (0, [])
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
      -> StateT (Natural, [PreparedDependentSlot]) (Either InterpretingError)
          (Strings.TemplatePiece InterpretedValue)
    classify (TemplateLiteral literal) =
      Strings.TemplateLiteralPiece <$> lift (Strings.validateDatraString literal)
    classify (TemplateInterpolation value) = do
      index <- state (\(i, cs) -> (i, (i + 1, cs)))
      capture <- lift (evaluateSlot index (captureDescriptor value))
      state (\(i, cs) -> ((), (i, capture : cs)))
      pure (Strings.TemplateCapturePiece
        (preparedDependentSlotTarget capture)
        (preparedDependentSlotPositionalDomain capture))
