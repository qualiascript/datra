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
  , ValuePresentation (DeclarationPresentation)
  , compareIntegerLimitValues
  , minusValue
  , naturalValue
  , presentCanonicalValue
  , presentValueWith
  , renderValuePresentation
  )
import DatraTypes.Scope (Scope)
import DatraTypes.Strings qualified as Strings
import Evaluation.Scope.Lookup (recoverVisibleDeclarationInScope)

presentValueInScope :: Scope -> InterpretedValue -> Either InterpretingError ValuePresentation
presentValueInScope scope = presentValueWith (recoverDirectInScope scope) tryNegatedPositive
  where
    tryNegatedPositive value
      | compareIntegerLimitValues value (naturalValue 0) == Right LT =
          either (const Nothing) Just (minusValue value)
      | otherwise = Nothing

canonicalValueTextInScope :: Scope -> InterpretedValue -> Either InterpretingError String
canonicalValueTextInScope scope = fmap renderValuePresentation . presentValueInScope scope

recoverDirectInScope :: Scope -> InterpretedValue -> Maybe ValuePresentation
recoverDirectInScope scope value =
  DeclarationPresentation . SimpleIdentifierString
    <$> (recoverVisibleDeclarationInScope scope recoverFromCanonical >>= Strings.nonEmptyFromText)
  where
    recoverFromCanonical canonical = case presentCanonicalValue canonical value of
      Right (DecisionProved name) -> Just name
      _ -> Nothing
