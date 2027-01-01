-- | Internal AST representation separating core semantic expressions from
-- transient pre-rewrite surface syntax ('SurfaceSyntax').
--
-- External modules must import 'DatraLanguage.AST' (for core expressions,
-- keeping 'SurfaceSyntax' opaque) or 'DatraLanguage.AST.Surface' (strictly for
-- parsing, phrase matching, and rewrite container boundary opening).
module DatraLanguage.AST.Internal
  ( SimpleIdentifierString (..)
  , GenericPolarity (..)
  , GenericArgument (..)
  , DeclarationModifier (..)
  , DependentDeclarationBody (..)
  , DependentDeclaration (..)
  , BranchIndexTag
  , BranchIndex
  , ProviderDepthTag
  , ProviderDepth
  , DeclarationBranchReference (..)
  , DeclarationBranchProvider (..)
  , BranchCapture (..)
  , branchCaptureExpressions
  , LiteralTemplatePart (..)
  , SequenceSeparator (..)
  , ReverseOperator (..)
  , lowerReverseOperator
  , SurfaceSyntax (..)
  , Expression (..)
  ) where

import Data.Foldable (toList)
import Data.List.NonEmpty (NonEmpty)
import DatraLanguage.Identifier (SimpleIdentifierString (..))
import DatraLanguage.SlotIndex (SlotIndex)
import DatraLanguage.StringTemplate (StringTemplateBody)

-- | The quantifier-like polarity of a function-owned generic binder.
data GenericPolarity
  = GenericProduct
  | GenericSum
  deriving (Eq, Ord, Show)

-- | A generic introduction carries an ordinary expression head checked as an
-- optional identifier expression (e.g. @$"T"@ or @$"T"?@) and an optional
-- bound (omitted bound defaults to @Any@).
data GenericArgument expression = GenericArgument
  { genericArgumentPolarity :: GenericPolarity
  , genericArgumentName :: expression
  , genericArgumentBound :: Maybe expression
  }
  deriving (Eq, Ord, Show)

-- | Modifier applications in a declaration are recorded from the innermost
-- application to the outermost application: the right-to-left order in which
-- declared syntax is expanded.
data DeclarationModifier
  = DeclarationLet
  | DeclarationDef
  | DeclarationRule
  deriving (Bounded, Enum, Eq, Ord, Show)

-- | Total 3-case body of a dependent declaration, making an empty declaration
-- with neither annotation nor value unrepresentable.
data DependentDeclarationBody expr
  = DeclaredType expr
  | DeclaredValue expr
  | DeclaredTypedValue expr expr
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

data DependentDeclaration expr = DependentDeclaration
  { dependentDeclarationHead :: expr
  , dependentDeclarationModifierApplications :: [DeclarationModifier]
  , dependentDeclarationBody :: DependentDeclarationBody expr
  }
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

data BranchIndexTag

-- | Zero-based ordinal selecting one alternative branch of a declaration head.
type BranchIndex = SlotIndex BranchIndexTag

data ProviderDepthTag

-- | Zero-based relative nesting depth of an enclosing opened declaration provider.
type ProviderDepth = SlotIndex ProviderDepthTag

-- | A lexical declaration head and the ordinal of its selected alternative.
-- The head is reference metadata, not an expression to evaluate.
data DeclarationBranchReference expression = DeclarationBranchReference
  { declarationReferenceHead :: expression
  , declarationReferenceBranch :: !BranchIndex
  , declarationReferenceProvider :: Maybe (DeclarationBranchProvider expression)
  }
  deriving (Eq, Ord, Show)

-- | An explicit operand is evaluated in the caller. A branch rewritten in
-- the body of a scope open refers to that lexical open by relative depth.
data DeclarationBranchProvider expression
  = CallerProvider expression
  | EnclosingProvider !ProviderDepth
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

-- | Scoping witness carried on each capture of a 'DeclarationBranchApplication',
-- recorded directly by Stage-3 syntax rewriting from 'isBlockCaptureTarget'
-- and the branch's compiled capture-group tree.
data BranchCapture expression
  = ExpressionBranchCapture expression
  | BlockBranchCapture expression
  | GroupedBranchCaptures (NonEmpty [BranchCapture expression])
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

-- | Extract every captured expression in left-to-right order (total across
-- leaf captures and nested sibling groups).
branchCaptureExpressions :: BranchCapture expression -> [expression]
branchCaptureExpressions = toList

-- | Structured body of a backtick literal template (@`...`@). Keeping
-- template-level grouping, coalized capture groups, sequence, alternation,
-- optionality, and capture boundaries distinct from ordinary expression
-- operators ensures captures such as @%(Block?)@ or @%(Nat | Str)@ are never
-- confused with @%Block?@ or @%Nat | %Str@.
data LiteralTemplatePart expression
  = LiteralTemplateLiteral String
  | LiteralTemplateCapture expression
  | LiteralTemplateSequence (NonEmpty (LiteralTemplatePart expression))
  | LiteralTemplateCoalizedGroup (NonEmpty (LiteralTemplatePart expression))
  | LiteralTemplateEither
      (LiteralTemplatePart expression)
      (LiteralTemplatePart expression)
  | LiteralTemplateOptional (LiteralTemplatePart expression)
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

-- | Source separator between adjacent elements of an open 'UnresolvedSequence'.
-- 'LineSeparator' is soft layout; 'SemicolonSeparator' is a hard expression
-- separator that never matches template @PatSpace@.
data SequenceSeparator
  = LineSeparator
  | SemicolonSeparator
  deriving (Eq, Ord, Show)

-- | Written left-to-right reverse infix operator, retained transiently until
-- declarative syntax rewriting lowers it to its canonical form.
data ReverseOperator
  = ReverseSpecificationOp
  | ReverseOverloadOp
  | ReverseSafeOverloadOp
  deriving (Eq, Ord, Show)

-- | Lower a reverse infix operator with its written @(left, right)@ operands
-- into its canonical core expression.
lowerReverseOperator :: ReverseOperator -> Expression -> Expression -> Expression
lowerReverseOperator ReverseSpecificationOp left right = MapSpecification right left
lowerReverseOperator ReverseOverloadOp left right = Overload right left
lowerReverseOperator ReverseSafeOverloadOp left right = SafeOverload right left

-- | Transient pre-rewrite surface syntax, opaque outside
-- 'DatraLanguage.AST.Surface' and eliminated during declarative syntax
-- rewriting before evaluation.
data SurfaceSyntax
  -- | Explicit parenthesized grouping @(expr)@. Opened and eliminated by
  -- 'SyntaxRewriting.Containers' so downstream evaluation never observes it.
  = SyntaxGroup !Expression
  -- | Unparenthesized @;@- and/or @\n@-separated sequence of at least two
  -- elements, lowered to an ordered map/sequence during rewriting.
  | UnresolvedSequence !Expression !(NonEmpty (SequenceSeparator, Expression))
  -- | Semicolon-terminated statement sequence (@a;@ or @a; b;@), admitted
  -- strictly by @Datra.Block@ captures and lowered to 'AtlasMap' before evaluation.
  | TerminatedSequence !(NonEmpty Expression)
  -- | Single-line horizontal phrase whose application boundaries remain
  -- unresolved until declarative syntax selects its extent.
  | UnresolvedApplication ![Expression]
  -- | Symbolic word not claimed by the core grammar; resolved by declarative
  -- syntax rewriting.
  | UnresolvedSyntaxLiteral !String
  -- | Unified tight @@ access expression. Rewriting classifies the receiver
  -- lazily into either a lexical syntax provider (qualified phrase selection)
  -- or an ordinary map receiver (lowered to 'MapAccess').
  | AccessExpression !Expression !Expression
  -- | Written reverse-order infix operator (@<~@, @>>@, @>>>@), lowered to
  -- 'MapSpecification', 'Overload', or 'SafeOverload' during rewriting.
  | SurfaceReverseInfix !ReverseOperator !Expression !Expression
  deriving (Eq, Ord, Show)

-- | Unevaluated Datra syntax. Capabilities and silent coercions are resolved
-- later by the type checker and interpreter, not while constructing the AST.
data Expression
  = EllipsisLiteral
  | Skip
  | StringTemplate (StringTemplateBody Expression)
  | LiteralTemplate (LiteralTemplatePart Expression)
  | IdentifierExpression Expression
  | AtlasMap [Expression]
  | ArgumentativeMap [Expression]
  | CoalizedMap [Expression]
  | MapExpansion Expression Expression
  | SuperEllipsisRange Expression Expression
  | SuperEllipsisRangePlus Expression
  | SuperEllipsisRangeMinus Expression
  | EitherType Expression Expression
  | OptionalType Expression
  | MaybeThen Expression Expression
  | Addition Expression Expression
  | Subtraction Expression Expression
  | Plus Expression
  | Minus Expression
  | Equality Expression Expression
  | Inequality Expression Expression
  | LessThan Expression Expression
  | LessThanOrEqual Expression Expression
  | GreaterThan Expression Expression
  | GreaterThanOrEqual Expression Expression
  | Fun Expression
  | GenericIntroductionExpression (GenericArgument Expression)
  | FunctionTypeExpression Expression Expression
  | FunctionApplication Expression Expression
  | DeclarationExpression (DependentDeclaration Expression)
  | DeclarationBranchApplication (DeclarationBranchReference Expression) [BranchCapture Expression]
  | IdentifierReference SimpleIdentifierString
  | Lookup Expression
  | Multiplication Expression Expression
  | Exponentiation Expression Expression
  | MapConcatenation Expression Expression
  -- | Evaluate an expression with the left operand opened as its lexical
  -- scope. Named access is the ordinary identifier-body case.
  | ScopedExpression Expression Expression
  | MapAccess Expression Expression
  | MapSpecification Expression Expression
  | Overload Expression Expression
  | SafeOverload Expression Expression
  -- | Opaque wrapper around pre-rewrite surface syntax. Constructors live
  -- strictly behind 'DatraLanguage.AST.Surface' so evaluation and semantic
  -- analysis remain exhaustive on core expressions without ever inspecting or
  -- stripping surface boundaries.
  | SurfaceExpression !SurfaceSyntax
  deriving (Eq, Ord, Show)
