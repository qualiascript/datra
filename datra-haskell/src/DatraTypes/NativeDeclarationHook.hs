-- | Structural identities for host implementations of ordinary dependent
-- declarations. The application evaluator owns invocation; this type contains
-- no callback, scope, or runtime state.
module DatraTypes.NativeDeclarationHook
  ( NativeDeclarationHook (..)
  ) where

data NativeDeclarationHook
  = ExpressionBlockDeclarationHook
  deriving (Eq, Ord, Show)
