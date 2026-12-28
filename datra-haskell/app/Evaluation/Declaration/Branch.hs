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
import DatraLanguage.SlotIndex (nextSlot, zeroSlot)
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
  , nonSingletonTypeValue
  , prepareDependentSlot
  , requireNonSingletonTypeAnnotation
  )
import DatraTypes.Evaluation (Interpreter)
import DatraTypes.Strings qualified as Strings
import StringInterpolation
  ( CaptureSlot
  , DependentBindingKind (..)
  , DependentSlot
  , DependentSlotHeader (..)
  , captureDescriptor
  , dependentSlotHeader
  , dependentSlotTarget
  )

prepareDependentSlotWith
  :: Interpreter
  -> DependentSlot Expression
  -> Either InterpretingError PreparedDependentSlot
prepareDependentSlotWith evaluate slot = do
  schema <- evaluate (dependentSlotTarget slot)
  (mNameExpr, binding, validatedSchema) <- case dependentSlotHeader slot of
    UnnamedCaptureSlot -> pure (Nothing, UnnamedSlot, schema)
    NamedCaptureSlot nameExpr bindingKind -> do
      validated <- case bindingKind of
        TypedBinding -> nonSingletonTypeValue <$> requireNonSingletonTypeAnnotation schema
        ValueBinding -> Right schema
      let (stripped, optional) = case requiredIdentifierExpression nameExpr of
            Just present -> (present, True)
            Nothing -> (nameExpr, False)
      mBinder <- evaluateStaticIdentifierName evaluate stripped
      binder <- maybe (Left AmbiguousStringTemplate) Right mBinder
      slotBinding <- makeSlotBinding optional (Just binder)
      pure (Just nameExpr, slotBinding, validated)
  pure (prepareDependentSlot mNameExpr binding validatedSchema)

prepareDependentDeclarationBranchWith
  :: (CaptureSlot -> Interpreter)
  -> NonEmpty (StringTemplateInterpolation Expression)
  -> Either InterpretingError PreparedDependentDeclaration
prepareDependentDeclarationBranchWith evaluateTarget =
  prepareDependentDeclarationBranchWithSlots
    (\slot -> prepareDependentSlotWith (evaluateTarget slot))

prepareDependentDeclarationBranchWithSlots
  :: (CaptureSlot -> DependentSlot Expression -> Either InterpretingError PreparedDependentSlot)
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
      capture <- lift (evaluateSlot slot (captureDescriptor value))
      state (\(s, cs) -> ((), (s, capture : cs)))
      pure (Strings.TemplateCapturePiece
        (preparedDependentSlotTarget capture)
        (preparedDependentSlotPositionalDomain capture))
