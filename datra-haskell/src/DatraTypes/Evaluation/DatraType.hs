-- | The operations every runtime Datra type must provide.
--
-- Datra values are also singleton or federated types.  Construction therefore
-- requires an explicit dictionary naming the implementation used for the two
-- fundamental typing operations.  Keeping this dictionary data-only avoids
-- tying the runtime representation to the current Haskell evaluator: a future
-- self-hosted standard library can select the same capabilities declaratively.
module Evaluation.DatraType
  ( SyntaxCategory (..)
  , IntegerRangeKind (..)
  , PrimitiveType (..)
  , DatraType
  , DatraTypeFamily (..)
  , structuralDatraType
  , functionDatraType
  , primitiveDatraType
  , expressionBlockDatraType
  , declarationExpressionDatraType
  , composedStructuralDatraType
  , datraTypeFamily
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

newtype TypeImplementations = TypeImplementations
  { implementationFamily :: DatraTypeFamily }
  deriving (Eq, Show)

newtype DatraType = DatraType TypeImplementations
  deriving (Eq, Show)

structuralDatraType :: DatraType
structuralDatraType = makeDatraType StructuralTypeFamily

composedStructuralDatraType
  :: [DatraType]
  -> DatraType
composedStructuralDatraType _ = structuralDatraType

functionDatraType :: DatraType
functionDatraType = makeDatraType FunctionTypeFamily

primitiveDatraType :: PrimitiveType -> DatraType
primitiveDatraType kind =
  makeDatraType (PrimitiveTypeFamily kind)

-- | The family of closed execution-block values. The block itself is total;
-- its yielded value is not coerced into this family.
expressionBlockDatraType :: DatraType
expressionBlockDatraType = makeDatraType ExpressionBlockTypeFamily

-- | The family of declaration expressions accepted by declaration modifiers
-- and validated at expression-block boundaries.
declarationExpressionDatraType :: DatraType
declarationExpressionDatraType = makeDatraType DeclarationExpressionTypeFamily

makeDatraType :: DatraTypeFamily -> DatraType
makeDatraType = DatraType . TypeImplementations

datraTypeFamily
  :: DatraType
  -> DatraTypeFamily
datraTypeFamily =
  implementationFamily . datraTypeImplementations

datraTypeImplementations :: DatraType -> TypeImplementations
datraTypeImplementations (DatraType implementations) = implementations
