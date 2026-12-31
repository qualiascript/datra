-- | Sole scope-indexed canonical presentation authority in @datra-runtime@.
-- Delegates layer visibility and @StrictImport@ conflict resolution to
-- 'Evaluation.Scope.Lookup.recoverVisibleDeclarationInScope'.
module Evaluation.Scope.Presentation
  ( presentValueInScope
  , canonicalValueTextInScope
  ) where

import DatraLanguage.AST (SimpleIdentifierString (..))
import DatraTypes
  ( Decision (DecisionProved)
  , InterpretedValue
  , InterpretingError
  , PresentationOutcome
  , ValuePresentation (DeclarationPresentation)
  , integerLimitIsNegative
  , minusValue
  , presentCanonicalValue
  , presentValueWith
  , requireCanonicalValueText
  , requireIntegerLimit
  )
import DatraTypes.Scope (Scope)
import DatraTypes.Strings qualified as Strings
import Evaluation.Scope.Lookup (recoverVisibleDeclarationInScope)

presentValueInScope :: Scope -> InterpretedValue -> PresentationOutcome
presentValueInScope scope = presentValueWith (recoverDirectInScope scope) tryNegatedPositive
  where
    tryNegatedPositive value = case requireIntegerLimit value of
      Right limit | integerLimitIsNegative limit ->
        either (const Nothing) Just (minusValue value)
      _ -> Nothing

canonicalValueTextInScope :: Scope -> InterpretedValue -> Either InterpretingError String
canonicalValueTextInScope scope = requireCanonicalValueText . presentValueInScope scope

recoverDirectInScope :: Scope -> InterpretedValue -> Maybe ValuePresentation
recoverDirectInScope scope value =
  DeclarationPresentation . SimpleIdentifierString
    <$> (recoverVisibleDeclarationInScope scope recoverFromCanonical >>= Strings.nonEmptyFromText)
  where
    recoverFromCanonical canonical = case presentCanonicalValue canonical value of
      Right (DecisionProved name) -> Just name
      _ -> Nothing
