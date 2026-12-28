-- | Capability keys selecting the typing family (specification and
-- subfederation operations) of an evaluated Datra value.
module Evaluation.DatraType
  ( SyntaxCategory (..)
  , IntegerRangeKind (..)
  , PrimitiveType (..)
  , DatraTypeFamily (..)
  ) where

-- | Host-provided primitive families exposed through declarations in
-- @libs/std.datra@.  These names are capabilities, not language-level
-- bindings; the standard library remains responsible for publishing them.
data SyntaxCategory
  = ExpressionAST
  | BlockAST
  | DependentArgumentAST
  | IdentifierExpressionAST
  deriving (Eq, Show)

data IntegerRangeKind
  = IntegerRangeKind
  | ValuedIntegerRangeKind
  deriving (Eq, Ord, Show)

data PrimitiveType
  = AnyPrimitive
  | OrdinalPrimitive
  | SyntaxPrimitive SyntaxCategory
  | RangePrimitive IntegerRangeKind
  | PrimitiveFunctionBodyPrimitive
  deriving (Eq, Show)

-- | One family owns both fundamental typing operations. Keeping this as one
-- capability key makes it impossible to construct a type whose specification
-- and subfederation implementations come from different families.
data DatraTypeFamily
  = StructuralTypeFamily
  | FunctionTypeFamily
  | PrimitiveTypeFamily PrimitiveType
  | ExpressionBlockTypeFamily
  | DeclarationExpressionTypeFamily
  deriving (Eq, Show)
