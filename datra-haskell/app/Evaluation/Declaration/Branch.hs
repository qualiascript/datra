-- | Template-branch preparation for dependent declarations.
module Evaluation.Declaration.Branch
  ( prepareDependentDeclarationBranchWith
  ) where

import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (StateT, evalStateT, state)
import Data.List.NonEmpty (NonEmpty)
import DatraLanguage.AST
  ( Expression (AsciiStringLiteral)
  , SimpleIdentifierString (simpleIdentifierStringText)
  , StringTemplateInterpolation (StringTemplateInterpolation)
  )
import DatraTypes
  ( EvaluatedStringTemplateSegment
      ( EvaluatedStringTemplateCapture
      , EvaluatedStringTemplateLiteral
      )
  , InterpretingError
  , PreparedDependentDeclaration (PreparedDependentDeclaration)
  , PreparedDependentSlot
      ( preparedDependentSlotPositionalDomain
      , preparedDependentSlotTarget
      )
  , makeEvaluatedStringTemplate
  , prepareDependentSlot
  )
import DatraTypes.Evaluation (Interpreter)
import Numeric.Natural (Natural)
import StringInterpolation (DependentSlot (DependentSlot), captureDescriptor)

-- | Evaluate each non-literal template interpolation slot in order and produce
-- the prepared captures and evaluated string template.
prepareDependentDeclarationBranchWith
  :: (Natural -> Interpreter)
  -> NonEmpty (StringTemplateInterpolation Expression)
  -> Either InterpretingError PreparedDependentDeclaration
prepareDependentDeclarationBranchWith evaluateTarget parts = do
  prepared <- evalStateT (traverse preparePart parts) 0
  let captures = [capture | (Just capture, _) <- foldr (:) [] prepared]
      segments = fmap snd prepared
  pure (PreparedDependentDeclaration captures (makeEvaluatedStringTemplate segments))
  where
    preparePart
      :: StringTemplateInterpolation Expression
      -> StateT Natural (Either InterpretingError)
          (Maybe PreparedDependentSlot, EvaluatedStringTemplateSegment)
    preparePart (StringTemplateInterpolation value) = case value of
      AsciiStringLiteral literal ->
        pure (Nothing, EvaluatedStringTemplateLiteral literal)
      _ -> do
        index <- state (\current -> (current, current + 1))
        let DependentSlot name expressionValue = captureDescriptor value
        schema <- lift (evaluateTarget index expressionValue)
        let capture = prepareDependentSlot (simpleIdentifierStringText <$> name) schema
        pure
          ( Just capture
          , EvaluatedStringTemplateCapture
              index
              (preparedDependentSlotTarget capture)
              (preparedDependentSlotPositionalDomain capture)
          )
