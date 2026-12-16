-- | Template-branch preparation for dependent declarations.
-- Every @%expr@ interpolation in a declaration head remains a capture slot
-- (binding @it@ even when @expr@ evaluates to a singleton), while literal
-- segments are validated and coalesced through 'DatraTypes.Strings'.
module Evaluation.Declaration.Branch
  ( prepareDependentDeclarationBranchWith
  ) where

import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (StateT, evalStateT, state)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST
  ( Expression (AsciiStringLiteral)
  , SimpleIdentifierString (simpleIdentifierStringText)
  , StringTemplateInterpolation (StringTemplateInterpolation)
  )
import DatraTypes
  ( InterpretingError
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
  prepared <- evalStateT (traverse preparePart (NonEmpty.toList parts)) 0
  case [capture | Right capture <- prepared] of
    [] -> pure (LiteralDeclarationBranch (mconcat [literal | Left literal <- prepared]))
    first : rest ->
      case Strings.makeCompiledStringTemplate (toSegments 0 prepared) of
        Strings.ParameterizedTemplate template ->
          pure (ParameterizedDeclarationBranch (first :| rest) template)
        Strings.StaticTemplateLiteral literal ->
          pure (LiteralDeclarationBranch literal)
  where
    preparePart
      :: StringTemplateInterpolation Expression
      -> StateT Natural (Either InterpretingError)
          (Either (Maybe Strings.NonEmptyDatraString) PreparedDependentSlot)
    preparePart (StringTemplateInterpolation value) = case value of
      AsciiStringLiteral literal ->
        Left <$> lift (Strings.validateDatraString literal)
      _ -> do
        index <- state (\current -> (current, current + 1))
        let DependentSlot name expressionValue = captureDescriptor value
        schema <- lift (evaluateTarget index expressionValue)
        pure (Right (prepareDependentSlot (simpleIdentifierStringText <$> name) schema))

    toSegments _ [] = []
    toSegments index (Left Nothing : rest) = toSegments index rest
    toSegments index (Left (Just literal) : rest) =
      Strings.CompiledTemplateLiteral literal : toSegments index rest
    toSegments index (Right capture : rest) =
      Strings.CompiledTemplateCapture
        index
        (preparedDependentSlotTarget capture)
        (preparedDependentSlotPositionalDomain capture)
        : toSegments (index + 1) rest
