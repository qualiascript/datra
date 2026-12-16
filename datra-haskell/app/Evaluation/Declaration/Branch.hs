-- | Template-branch preparation for dependent declarations.
-- Every @%expr@ interpolation in a declaration head remains a capture slot
-- (binding @it@ even when @expr@ evaluates to a singleton), while literal
-- segments are validated and coalesced through 'Strings.compileStringTemplate'.
module Evaluation.Declaration.Branch
  ( prepareDependentDeclarationBranchWith
  ) where

import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (StateT, runStateT, state)
import Data.List.NonEmpty (NonEmpty (..))
import DatraLanguage.AST
  ( Expression (AsciiStringLiteral)
  , SimpleIdentifierString (simpleIdentifierStringText)
  , StringTemplateInterpolation (StringTemplateInterpolation)
  )
import DatraTypes
  ( InterpretedValue
  , InterpretingError
  , PreparedDependentDeclaration (..)
  , PreparedDependentSlot
      ( preparedDependentSlotPositionalDomain
      , preparedDependentSlotTarget
      )
  , prepareDependentSlot
  )
import DatraTypes.Evaluation (Interpreter)
import DatraTypes.Strings qualified as Strings
import Numeric.Natural (Natural)
import StringInterpolation (DependentSlot (DependentSlot), captureDescriptor)

prepareDependentDeclarationBranchWith
  :: (Natural -> Interpreter)
  -> NonEmpty (StringTemplateInterpolation Expression)
  -> Either InterpretingError PreparedDependentDeclaration
prepareDependentDeclarationBranchWith evaluateTarget parts = do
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
    classify (StringTemplateInterpolation value) = case value of
      AsciiStringLiteral literal ->
        Strings.TemplateLiteralPiece <$> lift (Strings.validateDatraString literal)
      _ -> do
        index <- state (\(i, cs) -> (i, (i + 1, cs)))
        let DependentSlot name expressionValue = captureDescriptor value
        schema <- lift (evaluateTarget index expressionValue)
        let capture = prepareDependentSlot (simpleIdentifierStringText <$> name) schema
        state (\(i, cs) -> ((), (i, capture : cs)))
        pure (Strings.TemplateCapturePiece
          (preparedDependentSlotTarget capture)
          (preparedDependentSlotPositionalDomain capture))
