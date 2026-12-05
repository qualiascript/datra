module DatraTypes.Scope.Protection
  ( ScopeHandoffDecision (..)
  ) where

-- | The disposition of a protected value crossing a lexical-scope boundary.
-- Scope handoff evaluation consumes this disposition.
data ScopeHandoffDecision
  = PreserveScopeProtection
  | TransferScopeProtection
  | RejectScopeProtection
  deriving (Eq, Show)
